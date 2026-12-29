import TheoremBBridge.SlopeWindowAssign

/-!
# Ordering invariant lines by their averaged exponents

The permutation selected by the cones is determined by the order of
the three exponents. It is unnecessary to assume any pointwise
domination on the original splitting.
-/

open MeasureTheory Manifold Bundle Filter Set
open RenormalisationCLT.Pesin
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {M : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    {μ : Measure M} [IsProbabilityMeasure μ] {α : ℝ}
    {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

theorem RateWindow.order (f : C1PlusHolderDiffeo I(3) M α)
    (hL : ∀ i, InvariantTangentLine 3 f (L i)) (H : RateWindow μ f L) :
    StrictMono (fun i => lineExponent 3 μ f (L i)) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · change lineExponent 3 μ f (L 0) < lineExponent 3 μ f (L 1)
    simpa only [Nat.cast_one,one_mul] using
      (hL 0).exponent_lt_of_pow f (hL 1) 1 (μ := μ)
        (.of_forall fun x => by rw [pow_one]; exact H.hs x)
  change lineExponent 3 μ f (L 1) < lineExponent 3 μ f (L 2)
  simpa only [Nat.cast_one,one_mul] using
    (hL 1).exponent_lt_of_pow f (hL 2) 1 (μ := μ)
      (.of_forall fun x => by rw [pow_one]; exact H.hsep x)

open Cone

theorem Cone.model_lengths {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (b : Coeff ≃L[ℝ] W) (A : W →L[ℝ] W) {r : Fin 3 → ℝ}
    (hA : ∀ i, A (column b i) = r i • column b i) (hu : ∀ i, ‖column b i‖ = 1)
    (hs : |r 0| < 1) (hc : |r 1| = 1) (hf : 1 < |r 2|) :
    ‖A (column b 0)‖ < 1 ∧ ‖A (column b 1)‖ = 1 ∧ 1 < ‖A (column b 2)‖ := by
  have h (i : Fin 3) : ‖A (column b i)‖ = |r i| := by
    rw [hA,norm_smul,hu,mul_one,Real.norm_eq_abs]
  exact ⟨(h 0).trans_lt hs,(h 1).trans hc,hf.trans_eq (h 2).symm⟩

namespace SmoothFrame
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (Q : SmoothFrame 3 M W) (b : Coeff ≃L[ℝ] W) {r : Fin 3 → ℝ}

/-- With full support, strict order of the actual exponents alone labels
the three cones. The perturbation tolerance is independent of the measure. -/
theorem ordered_lines (A : W →L[ℝ] W)
    (hA : ∀ i, A (column b i) = r i • column b i) (hu : ∀ i, ‖column b i‖ = 1)
    (hs : |r 0| < 1) (hc : |r 1| = 1) (hf : 1 < |r 2|) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ (f : C1PlusHolderDiffeo I(3) M α)
      {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
      (hL : ∀ i, InvariantTangentLine 3 f (L i)),
      (∀ x, ‖(Q.action f x).toContinuousLinearMap - A‖ < ε) →
      ∀ (μ : Measure M) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure],
      Ergodic f μ → StrictMono (fun i => lineExponent 3 μ f (L i)) →
      ∀ i x, dist (Q.observation (hL i) x) (antipodes (column b i)) < η := by
  obtain ⟨hs',hc',hf'⟩ := model_lengths b A hA hu hs hc hf
  let w := windowRadius A (column b)
  have hw : 0 < w := windowRadius_pos hs' hf'
  obtain ⟨ε,hε,h⟩ := tolerance (X := M) b A hA hs hc hf (lt_min hη hw)
  refine ⟨min ε w,lt_min hε hw,?_⟩
  intro f L hL hD μ hμ hpos he ho
  have hi : Function.Injective L := fun i j hij => ho.injective (congrArg (lineExponent 3 μ f) hij)
  obtain ⟨δ,γ,H,hsmall⟩ := h (fun x => (Q.action f x).toContinuousLinearMap)
    (fun x => (lt_min_iff.mp (hD x)).1)
  obtain ⟨σ,hσ⟩ := Q.assign b H he hL hi hu
  let R := fun i => L (σ.symm i)
  have hR : RateWindow μ f R := by
    refine Q.window A (column b) hs' hc' hf' f (fun i => hL (σ.symm i))
      (fun x => (lt_min_iff.mp (hD x)).2.le) ?_ μ
    intro i x
    have h' := (hσ (σ.symm i) x).trans (lt_min_iff.mp hsmall).2.le
    rwa [σ.apply_symm_apply] at h'
  have hm := hR.order f (fun i => hL (σ.symm i))
  have ht : StrictMono σ.symm := by
    intro i j hij
    exact ho.lt_iff_lt.mp (hm hij)
  intro i x
  have h' := (hσ (σ.symm i) x).trans_lt (lt_min_iff.mp hsmall).1
  rwa [σ.apply_symm_apply,ht.apply_eq] at h'

end SmoothFrame
end LedrappierYoung.StrongArc
