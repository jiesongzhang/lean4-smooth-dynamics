import PesinBridge.ReturnDistortion
import PesinBridge.SublinearVisits
import PesinBridge.FastArea

/-!
# Forward estimates on one block suffice for the distortion term

A positive-measure block supplies visits with arbitrarily small
relative waiting times. This gives the required strict growth gap for
the logarithm of the tangential Jacobian on every bounded tube.
-/

open Filter MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold MeasureTheory ENNReal
open SmoothDynamics.Pesin RenormalisationCLT.Pesin
open RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

namespace InvariantGraphs

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X ≃ X} {t : ℝ} {ψ : X → ℝ}

/-- The constants control every point of the tube simultaneously. -/
theorem ForwardHolderBlock.past (h : ForwardHolderBlock μ f t ψ)
    (he : Ergodic f μ) (hi : Measurable f.symm) (ht : 0 < t) :
    ∀ᵐ x ∂μ, ∀ R : ℝ, ∃ β C ε : ℝ, 0 < β ∧ 0 ≤ C ∧ ε < β * t ∧
      ∀ y ∈ Tube f t R x, PastHolder f ψ β C ε x y := by
  obtain ⟨A, r, β, C, D, hm, hp, hr, hβ, hc, hd, hforward⟩ := h
  let e : X ≃ᵐ X := ⟨f, he.measurable, hi⟩
  have hb : Ergodic f.symm μ := (show Ergodic e μ from he).symm
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (show 0 < β * t / D by positivity)
  have hgap : D * δ < β * t := by rw [mul_comm]; exact (lt_div_iff₀ hd).mp hδ'
  filter_upwards [ae_sublinear_visits hb hm hp hδ] with x hx R
  obtain ⟨K, hK⟩ := hx
  obtain ⟨B, hB, hbound⟩ := pastHolder_of_visits ht hr hc hd hforward hK R
  exact ⟨β, B, D * δ, hβ, hB, hgap, hbound⟩

theorem ForwardHolderBlock.volumeJacobian [BorelSpace X] [CompactSpace X] {du : ℕ} (h : ForwardHolderBlock μ f t ψ)
    (he : Ergodic f μ) (hi : Measurable f.symm) (ht : 0 < t)
    (hm : Measurable ψ) (hint : Integrable ψ μ)
    (ha : ∀ᵐ x ∂μ, (((μH[(du : ℝ)] : Measure X).restrict (FastLeaf f t x)).withDensity
      (fun y => ENNReal.ofReal (Real.exp (ψ y)))).map f =
      (μH[(du : ℝ)] : Measure X).restrict (FastLeaf f t (f x))) :
    VolumeJacobian μ f t du ψ := by
  refine ⟨hm, hint, ha, ?_⟩
  filter_upwards [h.past he hi ht] with x hx R _
  obtain ⟨β, C, ε, hβ, hc, hε, hb⟩ := hx R
  refine ⟨β, C, ε, hβ, hc, hε, ?_⟩
  have hmeas : MeasurableSet (Tube f t R x) := by
    unfold Tube
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun n =>
      measurableSet_le (measurable_const.dist (hi.iterate n)) measurable_const
  filter_upwards [ae_restrict_mem hmeas] with y hy
  exact hb y hy

end InvariantGraphs
