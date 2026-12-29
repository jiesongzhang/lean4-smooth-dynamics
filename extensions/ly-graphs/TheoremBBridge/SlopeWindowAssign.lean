import TheoremBBridge.SlopeWindowNormalize

/-!
# Matching the invariant lines without prescribing their order

If the three continuous invariant lines are distinct as fields,
the dominant coordinate is a permutation. This uses uniqueness
inside each cone, so no angle lower bound is needed.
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
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

namespace SmoothFrame

variable (Q : SmoothFrame 3 M W) {α : ℝ}
    {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
open Cone LedrappierYoung.Vertical

variable (b : Coeff ≃L[ℝ] W) {f : C1PlusHolderDiffeo I(3) M α}
    {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {r : Fin 3 → ℝ} {δ γ : ℝ}

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

theorem assign (H : Narrow (Q.inBasis b f) r δ γ)
    (he : Ergodic f μ) (hL : ∀ i, InvariantTangentLine 3 f (L i)) (hd : Function.Injective L)
    (hu : ∀ i, ‖column b i‖ = 1) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i x,
      dist (Q.observation (hL i) x) (antipodes (column b (σ i))) ≤
        2 * (‖b.toContinuousLinearMap‖ * (2 * δ / γ)) := by
  choose s hs using fun i => Q.locate b H he (hL i)
  choose p hp hm using fun i => Q.normalize b (hL i) (hs i)
  have hi : Function.Injective s := by
    intro i j hij
    have hp' := hp i
    rw [hij] at hp'
    have heq := H.unique hp' (hp j)
    apply hd
    funext x
    have hv := hm i x
    rw [heq] at hv
    have hn := (Q.q x).map_ne_zero_iff.mpr (b.map_ne_zero_iff.mpr
      (norm_ne_zero_iff.mp (((hp j).norm x).trans_ne one_ne_zero)))
    exact ((hL i).span hv hn).trans ((hL j).span (hm j x) hn).symm
  let σ := Equiv.ofBijective s ⟨hi,Finite.injective_iff_surjective.mp hi⟩
  exact ⟨σ,fun i => Q.near_column b H (hu _) (hL i) (hp i) (hm i)⟩

/-- A single derivative tolerance forces any desired line tolerance. -/
theorem matched_lines (A : W →L[ℝ] W)
    (hA : ∀ i, A (column b i) = r i • column b i) (hu : ∀ i, ‖column b i‖ = 1)
    (hs : |r 0| < 1) (hc : |r 1| = 1) (hf : 1 < |r 2|) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ (f : C1PlusHolderDiffeo I(3) M α)
      {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
      (hL : ∀ i, InvariantTangentLine 3 f (L i)),
      Ergodic f μ → Function.Injective L →
      (∀ x, ‖(Q.action f x).toContinuousLinearMap - A‖ < ε) →
      ∃ σ : Equiv.Perm (Fin 3), ∀ i x,
        dist (Q.observation (hL i) x) (antipodes (column b (σ i))) < η := by
  obtain ⟨ε,hε,h⟩ := tolerance (X := M) b A hA hs hc hf hη
  refine ⟨ε,hε,?_⟩
  intro f L hL he hd hD
  obtain ⟨δ,γ,H,hsmall⟩ := h (fun x => (Q.action f x).toContinuousLinearMap) hD
  obtain ⟨σ,hσ⟩ := Q.assign b H he hL hd hu
  exact ⟨σ,fun i x => (hσ i x).trans_lt hsmall⟩

end SmoothFrame
end LedrappierYoung.StrongArc
