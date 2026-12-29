import PesinBridge.AEPast
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityReference
import PesinBridge.ReturnShrink
import PesinBridge.JacobianDistortion
import PesinBridge.JacobianIterate
import PesinBridge.MeasurableAnchor
import PesinBridge.FastAtoms

/-!
# From a one-step leaf Jacobian to conditional densities

Apply the shrinking-atom criterion of Castro's library. The geometric
data need neither a choice of a good point on every atom nor an
iterated change-of-variables hypothesis. Absolute continuity is used
only in the direction from the disintegration to the reference.
-/

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped ENNReal
open RenormalisationCLT.Pesin RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalCylinder
open SmoothDynamics.ConditionalTransport

namespace InvariantGraphs

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X ≃ X} {t : ℝ} {P : MeasurablePartition X}
    {K : Kernel (ℕ → Bool) X} {ψ : X → ℝ}

/-- An atomwise reference kernel with a one-step Jacobian. Hölder
constants may depend on the center and grow into the past. -/
structure LeafJacobian (μ : Measure X) [IsProbabilityMeasure μ] (f : X ≃ X)
    (t : ℝ) (P : MeasurablePartition X) (K : Kernel (ℕ → Bool) X) (ψ : X → ℝ) : Prop where
  meas : Measurable ψ
  finite : ∀ᵐ x ∂μ, K (P.index x) univ ≠ ∞
  carrier : ∀ᵐ x ∂μ, ∀ᵐ y ∂K (P.index x), P.index y = P.index x
  support : ∀ᵐ x ∂μ, TubeSupport f t x (K (P.index x))
  ac : ∀ᵐ x ∂μ, law μ P.index x ≪ K (P.index x)
  step : ∀ᵐ x ∂μ, (((K (P.index x)).restrict (atom f P.index x 1)).withDensity
    (fun y => ENNReal.ofReal (Real.exp (ψ y)))).map f = K (P.index (f x))
  distortion : ∀ᵐ x ∂μ, ∃ β C ε : ℝ, 0 < β ∧ 0 ≤ C ∧ ε < β * t ∧
    ∀ᵐ y ∂K (P.index x), PastHolder f ψ β C ε x y

/-- Unnormalized leaf law with the backward Jacobian density. -/
noncomputable def weightedLeaf (f : X ≃ X) (P : MeasurablePartition X)
    (K : Kernel (ℕ → Bool) X) (ψ : X → ℝ) (x : X) : Measure X :=
  (K (P.index x)).withDensity (backwardJacWeight f.symm ψ x)

omit [Nonempty X] in
theorem LeafJacobian.good (j : LeafJacobian μ f t P K ψ) (p : FastAtoms μ f t P)
    (hi : Measurable f.symm) :
    ∀ᵐ x ∂μ, (weightedLeaf f P K ψ x univ ≠ 0 ∧ weightedLeaf f P K ψ x univ ≠ ∞) ∧
      (∀ᵐ y ∂K (P.index x), P.index y = P.index x) ∧
      ∀ᵐ y ∂K (P.index x), Summable (backwardLogJacTerm f.symm ψ x y) := by
  filter_upwards [p.outer, j.distortion, j.finite, j.carrier, j.ac] with x hx hd hfin hb hac
  obtain ⟨R, hR⟩ := hx
  obtain ⟨β, C, ε, hβ, hC, hgap, hψ⟩ := hd
  have hw (y) (hy : y ∈ P.atom x) (h : PastHolder f ψ β C ε x y) :=
    backwardJacWeight_bounds_of_tube hβ hC hgap h (hR hy)
  refine ⟨?_, hb, (hb.and hψ).mono fun y hy => (hw y hy.1 hy.2).1⟩
  have hp : K (P.index x) univ ≠ 0 := fun h => by simpa using hac h
  exact withDensity_backwardJacWeight_mass hi j.meas x _ hp hfin ENNReal.ofReal_ne_top
    ((hb.and hψ).mono fun y hy => (hw y hy.1 hy.2).2.2)

theorem ae_condMeasure_eq_law (P : MeasurablePartition X) (μ : Measure X)
    [IsProbabilityMeasure μ] :
    ∀ᵐ x ∂μ, P.condMeasure μ x = law μ P.index x := by
  filter_upwards [ae_condDistrib_eq_map_law (μ := μ) measurable_id P.measurable_index] with x hx
  rw [Measure.map_id] at hx
  exact hx

set_option maxHeartbeats 1300000 in
/-- The normalized backward Jacobian gives the actual conditional law. -/
theorem LeafJacobian.density [IsSFiniteKernel K] (j : LeafJacobian μ f t P K ψ)
    (p : FastAtoms μ f t P) (he : Ergodic f μ) (hc : Continuous f)
    (hi : Measurable f.symm) (ht : 0 < t) :
    ∀ᵐ x ∂μ, law μ P.index x = normalizeReference (weightedLeaf f P K ψ x) := by
  let e : X ≃ᵐ X := ⟨f, he.measurable, hi⟩
  have hf := he.toMeasurePreserving
  have ha := P.measurable_index
  obtain ⟨R, D, hD, hpos, hout⟩ := p.block
  have hshrink := ae_atom_shrinks_of_tube (a := P.index) he ht hD hpos hout
  have hgood := j.good p hi
  obtain ⟨b, hb, hrep⟩ := measurable_anchor ha hgood
  have hsum : ∀ᵐ x ∂μ, ∀ᵐ y ∂K (P.index x), Summable (backwardLogJacTerm f.symm ψ x y) :=
    hgood.mono fun _ hx => hx.2.2
  have hall := ae_reference_atom_pos (a := P.index) (K := fun x => K (P.index x))
    hf hc p.inner j.support
  have hjac := ae_iterate_jacobian (m := fun x => K (P.index x))
    (P := fun x y => Summable (backwardLogJacTerm f.symm ψ x y))
    hf ha p.increasing j.carrier j.step hsum
  have hl := ae_condMeasure_eq_law P μ
  suffices hh : ∀ᵐ x ∂μ, P.condMeasure μ x = normalizeReference (weightedLeaf f P K ψ x) from
    (hl.and hh).mono fun _ hx => hx.1.symm.trans hx.2
  refine ae_condMeasure_eq_normalizeReference_of_ae_shrinking P e μ hf ?_ hshrink
    j.meas K hb (Classical.arbitrary X) ?_ ?_ ?_ (fun n => hall.mono fun _ hx => (hx n).ne') hjac
  · change Monotone (fun n : ℕ => MeasurableSpace.pi.comap (P.index ∘ f^[n]))
    apply monotone_nat_of_le_succ
    intro n
    simp only [Function.iterate_succ', ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono p.increasing
  · filter_upwards [hrep] with a ha'
    obtain ⟨heq, ⟨h0, htop⟩, hcar, _⟩ := ha'
    unfold weightedLeaf at h0 htop
    rw [heq] at h0 htop hcar
    exact ⟨h0, htop, hcar⟩
  · filter_upwards [hl, j.ac] with x hx hac
    rwa [hx]
  · have hs : ∀ᵐ a ∂μ.map P.index, ∀ᵐ y ∂K a,
        Summable (backwardLogJacTerm f.symm ψ (b a) y) := by
      filter_upwards [hrep] with a hx
      have hh := hx.2.2.2
      rwa [hx.1] at hh
    exact (ae_anchor_sum (P := P) hi j.meas hb j.ac hs).and hsum

end InvariantGraphs
