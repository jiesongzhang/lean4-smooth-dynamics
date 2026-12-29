import TheoremBBridge.ExampleFast

/-!
# A sharp backward rate in the smooth example

The uniform estimate on base segments gives an upper bound for the
distance of every backward pair. Arbitrarily close partners realize
the selected vertical rate, for each center.
-/

open Manifold Set Filter Topology Real
open scoped Topology
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c : ℝ} {F : X × Plane ≃ₜ X × Plane} {g : X → X × Plane}

theorem geometric_radius (c : ℝ) (n : ℕ) :
    (lam⁻¹ ^ n) ^ exponent c = exp (-log c * n) := by
  have hl := zero_lt_one.trans one_lt_lam
  have hlog := log_pos one_lt_lam
  rw [rpow_def_of_pos (by positivity), log_pow, log_inv, exponent]
  congr 1
  field_simp

theorem graph_upper (h : GraphProperties F g a b c) :
    ∃ C > (0 : ℝ), ∀ x : X, ∀ t : ℝ, |t| < 1 → ∀ n : ℕ,
      dist (F.symm^[n] (g (E t x))) (F.symm^[n] (g x)) ≤ C * exp (-log c * n) := by
  obtain ⟨_,C,_,hC,hk⟩ := ambient_bounds h
  refine ⟨C,hC,fun x t ht n => ?_⟩
  have hl := zero_lt_one.trans one_lt_lam
  have hp : 0 < lam⁻¹ ^ n := by positivity
  have hr := pow_le_one₀ (n := n) (show 0 ≤ lam⁻¹ by positivity) (inv_le_one_of_one_le₀ one_lt_lam.le)
  have hi : |lam⁻¹ ^ n * t| < lam⁻¹ ^ n := by
    rw [abs_mul, abs_of_pos hp]
    exact mul_lt_of_lt_one_right hp ht
  rw [backward_graph h, backward_graph h, inverse_iterate_action hl T_E, ← geometric_radius c]
  refine le_trans ?_ (hk (T.symm^[n] x) _ hp hr).2
  exact le_ciSup (ambient_bounded h.continuous _ _) ⟨_,hi⟩

private theorem log_asymptotic (u : ℕ → ℝ) {d C : ℝ} (hC : 0 < C)
    (hu : ∀ n : ℕ, u n ≤ C * exp (-d * n))
    (hl : ∀ s : ℝ, d < s → ∀ᶠ n : ℕ in atTop, exp (-s * n) < u n) :
    Tendsto (fun n : ℕ => log (u n) / n) atTop (𝓝 (-d)) := by
  refine tendsto_order.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
  · filter_upwards [hl (-y) (by linarith), eventually_gt_atTop (0 : ℕ)] with n hn hn'
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn'
    rw [lt_div_iff₀ hp]
    simpa only [log_exp, neg_neg] using log_lt_log (exp_pos _) hn
  have hlim : Tendsto (fun n : ℕ => log C / n + -d) atTop (𝓝 (-d)) := by
    simpa using ((tendsto_const_nhds (x := log C)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).add_const (-d)
  filter_upwards [hl (d+1) (by linarith), hlim.eventually (Iio_mem_nhds hy),
    eventually_gt_atTop (0 : ℕ)] with n hn hl' hn'
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hle := log_le_log ((exp_pos _).trans hn) (hu n)
  have hdiv := div_le_div_of_nonneg_right hle hp.le
  rw [log_mul hC.ne' (exp_pos _).ne', log_exp, add_div, mul_div_cancel_right₀ _ hp.ne'] at hdiv
  exact hdiv.trans_lt hl'

/-- The limiting backward log rate is achieved inside every segment. -/
theorem exact_partner (h : GraphProperties F g a b c) (x : X) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, |t| < r ∧
      Tendsto (fun n : ℕ => log (dist (F.symm^[n] (g (E t x))) (F.symm^[n] (g x))) / n)
        atTop (𝓝 (-log c)) := by
  obtain ⟨B,hB,hg⟩ := chart_comparison h
  obtain ⟨C,hC,hu⟩ := graph_upper h
  obtain ⟨t,ht,hs⟩ := h.separated (min r 1) (lt_min hr one_pos) x
  obtain ⟨hr',ht'⟩ := lt_min_iff.mp ht
  refine ⟨t,hr',log_asymptotic _ hC (hu x t ht') fun s hsc => ?_⟩
  filter_upwards [hs s hsc B] with n hn
  rw [backward_graph h, backward_graph h] at hn ⊢
  exact lt_of_mul_lt_mul_left (hn.trans_le (hg _ _).1) (zero_le_one.trans hB)

theorem subcritical (h : GraphProperties F g a b c) (x : X)
    {τ : ℝ} (hτ : τ < log c) {t : ℝ} (ht : |t| < 1) :
    g (E t x) ∈ FastLeaf F.toEquiv τ (g x) := by
  obtain ⟨C,hC,hu⟩ := graph_upper h
  refine ⟨log c,hτ,C,hC.le,Eventually.of_forall fun n => ?_⟩
  rw [dist_comm]
  exact hu x t ht n

end
end LedrappierYoung.CatModel
