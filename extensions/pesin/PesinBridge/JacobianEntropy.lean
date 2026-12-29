import PesinBridge.FastDensity
import PesinBridge.MeanTransfer

/-!
# Entropy of a partition with a leaf Jacobian

A normalized density gives an exact formula for the mass of the
one-step subatom. Its information differs from the log Jacobian by a
measurable coboundary. The log normalizing factor need not be integrable.
-/

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped ENNReal
open RenormalisationCLT.Pesin RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalCylinder
open SmoothDynamics.ConditionalTransport

namespace InvariantGraphs

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X ≃ X} {t : ℝ} {P : MeasurablePartition X}
    {K : Kernel (ℕ → Bool) X} {ψ : X → ℝ}

variable [IsSFiniteKernel K]

omit [CompactSpace X] [MetricSpace X] [BorelSpace X] in
theorem measurable_weightedLeaf_mass (P : MeasurablePartition X)
    (K : Kernel (ℕ → Bool) X) [IsSFiniteKernel K] (hi : Measurable f.symm)
    (hψ : Measurable ψ) :
    Measurable (fun x => weightedLeaf f P K ψ x univ) := by
  let L := K.comap P.index P.measurable_index
  have h := (measurable_uncurry_backwardJacWeight hi hψ).lintegral_kernel_prod_right (κ := L)
  simp only [weightedLeaf, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact h

variable [Nonempty X]

theorem LeafJacobian.reverse_ac (j : LeafJacobian μ f t P K ψ)
    (p : FastAtoms μ f t P) (he : Ergodic f μ) (hc : Continuous f)
    (hi : Measurable f.symm) (ht : 0 < t) :
    ∀ᵐ x ∂μ, K (P.index x) ≪ law μ P.index x := by
  filter_upwards [j.density p he hc hi ht, j.good p hi] with x hx hg
  rw [hx, normalizeReference]
  refine Measure.AbsolutelyContinuous.trans ?_
    (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr hg.1.2))
  exact withDensity_absolutelyContinuous' (measurable_backwardJacWeight hi j.meas x).aemeasurable
    (Eventually.of_forall (backwardJacWeight_ne_zero f.symm ψ x))

theorem LeafJacobian.law_support (j : LeafJacobian μ f t P K ψ)
    (p : FastAtoms μ f t P) (he : Ergodic f μ) (hc : Continuous f)
    (hi : Measurable f.symm) (ht : 0 < t) :
    ∀ᵐ x ∂μ, TubeSupport f t x (law μ P.index x) := by
  filter_upwards [j.reverse_ac p he hc hi ht, j.support] with x hac hs R hR
  obtain ⟨r, hr, hpos⟩ := hs R hR
  exact ⟨r, hr, fun y hy ε hε => hac.pos_mono (hpos y hy ε hε)⟩

set_option maxHeartbeats 800000 in
theorem LeafJacobian.atom_formula (j : LeafJacobian μ f t P K ψ)
    (p : FastAtoms μ f t P) (he : Ergodic f μ) (hc : Continuous f)
    (hi : Measurable f.symm) (ht : 0 < t) :
    let Z := fun x => (weightedLeaf f P K ψ x univ).toReal
    ∀ᵐ x ∂μ, mass μ f P.index x 1 = (Z x)⁻¹ * (Real.exp (-ψ x) * Z (f x)) := by
  let e : X ≃ᵐ X := ⟨f, he.measurable, hi⟩
  filter_upwards [j.density p he hc hi ht, j.step, j.good p hi] with x hd hs hg
  have hsum : ∀ᵐ y ∂K (P.index x), Summable (backwardLogJacTerm f.symm ψ x y) :=
    hg.2.2
  have hw := map_withDensity_backwardJacWeight e j.meas x _ _ hs (ae_restrict_of_ae hsum)
  have heq : weightedLeaf f P K ψ x (atom f P.index x 1) =
      ENNReal.ofReal (Real.exp (-ψ x)) * weightedLeaf f P K ψ (f x) univ := by
    have hu := congrArg (fun m : Measure X => m univ) hw
    rw [Measure.map_apply e.measurable MeasurableSet.univ, preimage_univ,
      ← restrict_withDensity (measurableSet_atom he.measurable P.measurable_index x 1),
      Measure.restrict_apply_univ, smul_apply, smul_eq_mul] at hu
    exact hu
  unfold mass Measure.real
  rw [hd, normalizeReference, smul_apply, smul_eq_mul, heq,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Integrability of the log Jacobian suffices for finite information
and the partial entropy formula. -/
theorem LeafJacobian.entropy (j : LeafJacobian μ f t P K ψ)
    (p : FastAtoms μ f t P) (he : Ergodic f μ) (hc : Continuous f)
    (hi : Measurable f.symm) (ht : 0 < t) (hint : Integrable ψ μ) :
    FiniteStep μ f P.index ∧ stepRate μ f P.index = ∫ x, ψ x ∂μ := by
  let Z := fun x => (weightedLeaf f P K ψ x univ).toReal
  let v := fun x => -Real.log (mass μ f P.index x 1)
  let w := fun x => -Real.log (Z x)
  have hz : ∀ᵐ x ∂μ, 0 < Z x := (j.good p hi).mono fun _ hx =>
    ENNReal.toReal_pos hx.1.1 hx.1.2
  have hv : Measurable v := (measurable_weight μ P.measurable_index
    (P.measurable_index.comp he.measurable)).ennreal_toReal.log.neg
  have hw : Measurable w := (measurable_weightedLeaf_mass P K hi j.meas).ennreal_toReal.log.neg
  have hp : ∀ᵐ x ∂μ, 0 ≤ v x := .of_forall fun _ =>
    neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg measureReal_le_one)
  have h : ∀ᵐ x ∂μ, 0 < mass μ f P.index x 1 ∧ v x - ψ x = w (f x) - w x := by
    filter_upwards [hz, he.toMeasurePreserving.quasiMeasurePreserving.ae hz,
      j.atom_formula p he hc hi ht] with x hx hy heq
    have hr := Real.exp_pos (-ψ x)
    unfold v w
    change mass μ f P.index x 1 = (Z x)⁻¹ * (Real.exp (-ψ x) * Z (f x)) at heq
    rw [heq, Real.log_mul (inv_pos.mpr hx).ne' (mul_pos hr hy).ne', Real.log_inv,
      Real.log_mul hr.ne' hy.ne', Real.log_exp]
    exact ⟨mul_pos (inv_pos.mpr hx) (mul_pos hr hy), by ring⟩
  obtain ⟨hv', heq⟩ := mean_transfer he.toMeasurePreserving hint hv hw hp (h.mono fun _ hx => hx.2)
  exact ⟨⟨h.mono fun _ hx => hx.1, hv'⟩, heq⟩

theorem LeafJacobian.base (j : LeafJacobian μ f t P K ψ)
    (p : FastAtoms μ f t P) (he : Ergodic f μ) (hc : Continuous f)
    (hi : Measurable f.symm) (ht : 0 < t) (hint : Integrable ψ μ)
    (hleaf : ∀ᵐ x ∂μ, ∀ R : ℝ, Tube f t R x ⊆ FastLeaf f t x) :
    BasePartition μ f t P.index := by
  exact ⟨P.measurable_index, p.increasing, p.leaf hleaf, p.inner,
    (finiteStep_iff_bddAbove he.measurable P.measurable_index).mp
      (j.entropy p he hc hi ht hint).1, j.law_support p he hc hi ht⟩

end InvariantGraphs
