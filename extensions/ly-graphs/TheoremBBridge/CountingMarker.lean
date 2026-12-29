import TheoremBBridge.CountingWindow
import TheoremBBridge.CountingReset

/-!
# From compact block midpoint tests to finite observed prefixes

Mark returns to a tube about the compact block. A sufficiently fine
observation just after each return pays for the length of the next gap.
This is the finite-prefix version of the marker construction in
LedrappierYoung.MarkerDecay. Only symbols through the midpoint index are
used, even though the geometric comparison may look twice as far.
-/

open MeasureTheory Filter Metric Set LedrappierYoung LedrappierYoung.Recurrent
open SmoothDynamics.Subordinate
open scoped NNReal

namespace InvariantGraphs.TwoSided.Counting

variable {X I : Type} [MetricSpace X] {T : X ≃ X} {K G : Set X}
    {L L' : ℝ≥0} {r t a ε D : ℝ} {N : ℕ} {w : X → I}

/-- Resolution increasing exponentially with the time to the next return. -/
def GapMesh (T : X ≃ X) (G : Set X) (w : X → I) (ε D : ℝ) (x : X) : Prop :=
  ∀ n : ℕ, (∀ i : ℕ, i < n → T.symm^[i] x ∉ G) →
    ∀ y, w x = w y → dist x y ≤ ε * scale (-D) n

theorem GapMesh.weaken {ε' D' : ℝ} {x : X} (h : GapMesh T G w ε D x)
    (he : ε ≤ ε') (he' : 0 < ε') (hd : D' ≤ D) : GapMesh T G w ε' D' x := by
  intro n hn y hy
  exact (h n hn y hy).trans (mul_le_mul he
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg hd) (Nat.cast_nonneg n)))
    (scale_pos _ _).le he'.le)

private theorem budget (hr : 0 < r) (ht : 0 < t) (L : ℝ≥0)
    (N g i : ℕ) (hi : i+1 ≤ 2*(N+1+g)) :
    (L : ℝ)^i * (r/2 * scale (-(2*((L:ℝ)+t))) (N+1) * scale (-(2*((L:ℝ)+t))) g)
      ≤ r/2 * scale (-t) (i+1) := by
  have hp : (L : ℝ)^i ≤ Real.exp (i * (L : ℝ)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ L.coe_nonneg
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
  refine (mul_le_mul_of_nonneg_right hp (mul_nonneg
    (mul_nonneg (half_pos hr).le (scale_pos _ _).le) (scale_pos _ _).le)).trans ?_
  rw [mul_assoc (r/2), mul_left_comm _ (r/2)]
  apply mul_le_mul_of_nonneg_left _ (half_pos hr).le
  simp only [scale, ← Real.exp_add, Real.exp_le_exp, Nat.cast_add, Nat.cast_one]
  have hl : (i : ℝ) + 1 ≤ 2 * ((N : ℝ) + 1 + g) := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_right hl (add_nonneg L.coe_nonneg ht.le), L.coe_nonneg]

/-- A variable window can be chosen from the known prefix, without
assuming any agreement after the midpoint index i. -/
theorem marker_comparison (hr : 0 < r) (ht : 0 < t) (hlip : LipschitzWith L T.symm)
    (H : TubeWindows T K r t a N)
    (htube : ∀ x ∈ G, ∃ z ∈ K, ∀ j : ℕ,
      dist (T.symm^[j] z) (T.symm^[j] x) ≤ r/2 * scale (-t) j)
    {x y : X} (hx : x ∈ G)
    (hmesh : ∀ m : ℕ, GapMesh T G w (r/2 * scale (-(2*((L:ℝ)+t))) (N+1))
      (2*((L:ℝ)+t)) (T.symm^[m] x))
    {i n : ℕ} (hi : N+1 ≤ i) (hin : i ≤ n) (hn : Names T.symm w n x y) :
    ∃ k : ℕ, 0 < k ∧ k ≤ i ∧
      dist (T.symm^[i] x) (T.symm^[i] y) ≤ scale (-a) k *
        max (dist (T.symm^[i-k] x) (T.symm^[i-k] y))
          (dist (T.symm^[i+k] x) (T.symm^[i+k] y)) := by
  classical
  let P (j : ℕ) := T.symm^[j] x ∈ G
  let m := Nat.findGreatest P (i - (N+1))
  have hm : m ≤ i - (N+1) := Nat.findGreatest_le _
  have hmem : P m := Nat.findGreatest_spec (Nat.zero_le _) (show P 0 from hx)
  let g := i - (N+1) - m
  let k := i - m
  have hgap : ∀ j : ℕ, j < g → T.symm^[j] (T.symm^[m+1] x) ∉ G := by
    intro j hj
    rw [← Function.iterate_add_apply]
    have h₁ : m < j + (m+1) := by omega
    exact Nat.findGreatest_is_greatest h₁ (by unfold g at hj; omega)
  have hlen : k = N + 1 + g := by unfold k g; omega
  have hsmall (j : ℕ) (hj : j ≤ 2*k) :
      dist (T.symm^[j] (T.symm^[m] x)) (T.symm^[j] (T.symm^[m] y)) ≤
        r/2 * scale (-t) j := by
    cases j with
    | zero =>
      have hh := hmesh m 0 (by simp) (T.symm^[m] y) (hn m (by omega))
      have hu : scale (-(2*((L:ℝ)+t))) (N+1) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
          (Nat.cast_nonneg _) (neg_nonpos.mpr (by positivity)))
      have hz (b : ℝ) : scale b 0 = 1 := by simp [scale]
      rw [hz, mul_one] at hh
      rw [hz, mul_one]
      exact hh.trans (mul_le_of_le_one_right (half_pos hr).le hu)
    | succ j =>
      have hbound := hmesh (m+1) g hgap (T.symm^[m+1] y) (hn (m+1) (by omega))
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        ← Function.iterate_succ_apply' T.symm m x, ← Function.iterate_succ_apply' T.symm m y]
      refine ((hlip.iterate j).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_pow]
      exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans
        (budget hr ht L N g j (by omega))
  obtain ⟨z, hz, hz'⟩ := htube _ hmem
  have h := H z hz (T.symm^[m] x) (T.symm^[m] y) k (by omega)
    (fun j _ => (hz' j).trans (mul_le_mul_of_nonneg_right
      (half_le_self hr.le) (scale_pos _ _).le))
    (fun j hj => (dist_triangle _ (T.symm^[j] (T.symm^[m] x)) _).trans
      ((add_le_add (hz' j) (hsmall j hj)).trans_eq (by ring)))
  refine ⟨k, by omega, by unfold k; omega, ?_⟩
  have h₁ : k + m = i := by unfold k; omega
  have h₂ : 2*k + m = i+k := by omega
  rw [show i - k = m by omega]
  simpa only [← Function.iterate_add_apply, h₁, h₂] using h

end InvariantGraphs.TwoSided.Counting
