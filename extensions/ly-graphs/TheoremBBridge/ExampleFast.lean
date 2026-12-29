import TheoremBBridge.ExampleAmbient
import TheoremBBridge.ExampleGlobal
import InvariantGraphs.Projection

/-!
# Local failure of fast-leaf saturation at every center

For each center and each radius, one partner works simultaneously
at every cutoff from the selected exponent up to the base exponent.
Both fast sets are formed with the actual global distances.
-/

open Manifold Set Filter Topology Real
open scoped Topology ContDiff Manifold
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c : ℝ} {F : X × Plane ≃ₜ X × Plane} {g : X → X × Plane}

theorem on_fast_line {t τ : ℝ} (ht : |t| ≤ 1) (hτ : τ < log lam) (x : X) :
    E t x ∈ FastLeaf T τ x := by
  have hl := zero_lt_one.trans one_lt_lam
  refine ⟨log lam, hτ, |t| / 2, by positivity, Eventually.of_forall fun n => ?_⟩
  have h : |lam⁻¹ ^ n * t| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < lam⁻¹ ^ n)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ one_lt_lam.le))).trans ht
  rw [inverse_iterate_action hl T_E, dist_comm, local_distance h, abs_mul,
    abs_of_pos (by positivity : 0 < lam⁻¹ ^ n),
    show -log lam * n = -((n:ℝ) * log lam) by ring,
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log hl, inv_pow]
  exact le_of_eq (by ring)

theorem backward_graph (h : GraphProperties F g a b c) (n : ℕ) (x : X) :
    F.symm^[n] (g x) = g (T.symm^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    apply F.injective
    rw [F.apply_symm_apply, h.invariant, T.apply_symm_apply]

theorem local_failure (h : GraphProperties F g a b c) (x : X) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ Metric.ball x r, (∀ τ, τ < log lam → y ∈ FastLeaf T τ x) ∧
      ∀ τ, log c ≤ τ → g y ∉ FastLeaf F.toEquiv τ (g x) := by
  obtain ⟨B,hB,hg⟩ := chart_comparison h
  obtain ⟨t,ht,hsep⟩ := h.separated (min r 1) (lt_min hr one_pos) x
  obtain ⟨ht₀,ht₁⟩ := lt_min_iff.mp ht
  refine ⟨E t x, ?_, fun _ hτ => on_fast_line ht₁.le hτ x, ?_⟩
  · rw [Metric.mem_ball, local_distance ht₁.le]
    linarith
  rintro τ hτ ⟨s,hs,C,_,he⟩
  obtain ⟨n,hn,hn'⟩ := (he.and (hsep s (hτ.trans_lt hs) (B*C))).exists
  change dist (F.symm^[n] (g x)) (F.symm^[n] (g (E t x))) ≤ C * exp (-s * n) at hn
  rw [backward_graph h, backward_graph h, dist_comm] at hn
  rw [backward_graph h, backward_graph h, mul_assoc] at hn'
  exact (not_lt_of_ge ((hg _ _).1.trans (mul_le_mul_of_nonneg_left hn
    (zero_le_one.trans hB)))) hn'

theorem nonsaturation (h : GraphProperties F g a b c)
    {τ : ℝ} (h₁ : log c ≤ τ) (h₂ : τ < log lam) (x : X) :
    ¬ g '' FastLeaf T τ x ⊆ FastLeaf F.toEquiv τ (g x) := by
  obtain ⟨y,_,hy,hy'⟩ := local_failure h x one_pos
  exact fun hs => hy' _ h₁ (hs ⟨y,hy _ h₂,rfl⟩)

end
end LedrappierYoung.CatModel
