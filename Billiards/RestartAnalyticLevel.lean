module

public import Billiards.RestartAnalyticDefining
public import Billiards.Level

/-!
# Compatibility with the level-set description of smooth ovals

If the positive level-set function used to define the table is analytic
at every wall point, it supplies local regular analytic defining functions.
-/

@[expose] public section

noncomputable section
namespace Billiards.AnalyticObstruction

open Entropy Rounding Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {F : E → ℝ}

/-- Analyticity and nonvanishing need only be checked at the chart center. -/
theorem AnalyticBoundary.of_local (h : ∀ q ∈ frontier O.body, ∃ G : E → ℝ,
    AnalyticAt ℝ G q ∧ fderiv ℝ G q ≠ 0 ∧
      ∀ᶠ p in 𝓝 q, (G p = 0 ↔ p ∈ frontier O.body) ∧ (G p < 0 ↔ p ∈ interior O.body)) :
    AnalyticBoundary O := by
  intro q hq
  obtain ⟨G, hg, hn, law⟩ := h q hq
  have hd := hg.fderiv.continuousAt.eventually
    (isClosed_singleton.isOpen_compl.mem_nhds (show
      fderiv ℝ G q ∈ ({0} : Set (E →L[ℝ] ℝ))ᶜ from hn))
  exact ⟨G, hg.eventually_analyticAt.and (hd.and law)⟩

variable [CompleteSpace E]

theorem analytic_of_positive (h : Positive F) (h₀ : F 0 < 1) (body : O.body = domain F)
    (ha : AnalyticOnNhd ℝ F (frontier O.body)) : AnalyticBoundary O := by
  apply AnalyticBoundary.of_local
  intro q hq
  have hg : AnalyticAt ℝ (fun p => F p - 1) q := (ha q hq).sub analyticAt_const
  have hn : fderiv ℝ (fun p => F p - 1) q ≠ 0 := by
    have der := ((ha q hq).differentiableAt.hasFDerivAt.sub_const (1:ℝ)).fderiv
    rw [der]
    rw [body] at hq
    intro e
    apply h.regular h₀ (h.boundary hq)
    rw [gradient, e, map_zero]
  refine ⟨fun p => F p - 1, hg, hn, Eventually.of_forall fun p => ?_⟩
  change (F p - 1 = 0 ↔ p ∈ frontier O.body) ∧ (F p - 1 < 0 ↔ p ∈ interior O.body)
  constructor
  · rw [sub_eq_zero, body]
    exact ⟨h.frontier_mem h₀, h.boundary⟩
  · rw [sub_neg, body]
    refine ⟨h.inner_mem, fun hi => ?_⟩
    exact lt_of_le_of_ne (show F p ≤ 1 from interior_subset hi)
      (fun eq => (h.frontier_mem h₀ eq).2 hi)

end Billiards.AnalyticObstruction
