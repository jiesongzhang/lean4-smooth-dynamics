import TheoremBBridge.CountingDimension
import LedrappierYoung.VariableWindow

/-!
# Decoupling the endpoints of a finite orbit segment

On a finite segment of length n the midpoint comparisons may have different
window lengths at every time. The initial distance is possibly very small.
A barrier with separate coefficients at the two ends preserves that small
factor, up to an exponentially small error from the unknown terminal data.
-/

open Filter MeasureTheory Metric Set LedrappierYoung
open SmoothDynamics.GrowthTransport
open scoped Topology NNReal

namespace InvariantGraphs.TwoSided.Counting

variable {N L : ℕ} {a u v : ℝ} {d : ℕ → ℝ}

/-- The initial and terminal bounds propagate independently through
windows of variable length. The bound v starts at L. Windows centered
before L may use points beyond L. -/
theorem split_decay (ha : 0 < a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hfront : ∀ i < N, d i ≤ u * scale (-a) i)
    (hback : ∀ i ≥ L, d i ≤ v)
    (hw : ∀ i, N ≤ i → i < L → ∃ k : ℕ, 0 < k ∧ k ≤ i ∧
      d i ≤ scale (-a) k * max (d (i-k)) (d (i+k))) (i : ℕ) :
    d i ≤ u * scale (-a) i + v * scale (-a) (L-i) := by
  classical
  let B (j : ℕ) := u * scale (-a) j + v * scale (-a) (L-j)
  have hp (j) : 0 ≤ B j := add_nonneg (mul_nonneg hu (scale_pos _ _).le)
    (mul_nonneg hv (scale_pos _ _).le)
  have inner (j : ℕ) (hj : B j < d j) : N ≤ j ∧ j < L := by
    constructor
    · by_contra! h
      exact hj.not_ge ((hfront j h).trans
        (le_add_of_nonneg_right (mul_nonneg hv (scale_pos _ _).le)))
    by_contra! h
    apply hj.not_ge
    refine (hback j h).trans ?_
    unfold B
    rw [Nat.sub_eq_zero_of_le h, show scale (-a) 0 = 1 by simp [scale], mul_one]
    exact le_add_of_nonneg_left (mul_nonneg hu (scale_pos _ _).le)
  have step (j k m : ℕ) (hj : j ≤ m + k) (hm : m ≤ j + k) :
      scale (-a) k * B m ≤ B j := by
    have aux (x y : ℕ) (h : x ≤ y + k) : scale (-a) k * scale (-a) y ≤ scale (-a) x := by
      rw [scale, scale, scale, ← Real.exp_add, ← add_mul, ← Nat.cast_add, add_comm k]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right
        (Nat.cast_le.mpr h) (neg_nonpos.mpr ha.le))
    unfold B
    rw [mul_add, mul_left_comm _ u, mul_left_comm _ v]
    exact add_le_add (mul_le_mul_of_nonneg_left (aux _ _ hj) hu)
      (mul_le_mul_of_nonneg_left (aux _ _ (by omega)) hv)
  by_contra! h
  let E := (Finset.range L).filter fun j => B j < d j
  have hi : i ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (inner i h).2, h⟩
  obtain ⟨j, hj, hmax⟩ := E.exists_max_image d ⟨i, hi⟩
  have hj' := (Finset.mem_filter.mp hj).2
  obtain ⟨k, hk, hkj, hd⟩ := hw j (inner j hj').1 (inner j hj').2
  obtain ⟨m, hm₁, hm₂, hm⟩ : ∃ m, j ≤ m + k ∧ m ≤ j + k ∧ d j ≤ scale (-a) k * d m := by
    rcases max_choice (d (j-k)) (d (j+k)) with he | he <;> rw [he] at hd
    · exact ⟨j-k, by omega, by omega, hd⟩
    · exact ⟨j+k, by omega, le_rfl, hd⟩
  have hbad : B m < d m := by
    apply lt_of_not_ge
    intro hb
    exact hj'.not_ge (hm.trans ((mul_le_mul_of_nonneg_left hb (scale_pos _ _).le).trans
      (step j k m hm₁ hm₂)))
  have hlt : scale (-a) k < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hk) (neg_lt_zero.mpr ha))
  have he : m ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (inner m hbad).2, hbad⟩
  exact (hm.trans_lt (mul_lt_of_lt_one_left ((hp m).trans_lt hbad) hlt)).not_ge (hmax m he)

variable {X I : Type} [MetricSpace X] {T : X ≃ X} {S : Set X} {p : X → I}
    {χ : ℝ} {K : ℝ≥0}

/-- At a sufficiently late fixed time, a long shared word contracts the
initial chord by an arbitrarily small factor, up to an exponential error.
The onset of the word length may depend on that fixed time. -/
def PrefixDecay (T : X ≃ X) (S : Set X) (p : X → I) (χ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ x ∈ S, ∀ y, Names T p n x y →
      dist (T^[m] x) (T^[m] y) ≤ ε * dist x y + scale (-χ) n

private theorem tail_bound (ha : 0 < a) {D : ℝ} (hD : 0 < D) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, D * scale (-a) (n / 4 - m) ≤ scale (-(a / 8)) n := by
  have hh := rate_le_scale ((hasRate_const hD).mul (scale_rate (-(a / 6))))
    (show 0 + -(a / 6) < -(a / 8) by linarith)
  filter_upwards [hh, eventually_ge_atTop (12 * (m+1))] with n hn hn'
  have hl : n ≤ 6 * (n / 4 - m) := by omega
  have hl' : (n : ℝ) ≤ 6 * ((n / 4 - m : ℕ) : ℝ) := by exact_mod_cast hl
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hD.le) hn
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hl' ha.le])

/-- The marker construction only needs to give midpoint tests through
the first quarter of each word. Lipschitz continuity takes care of the
initial bounded number of times. -/
theorem prefix_decay [CompactSpace X] (hlip : LipschitzWith K T) (ha : 0 < a)
    (hw : ∀ᶠ n in atTop, ∀ x ∈ S, ∀ y, Names T p n x y →
      ∀ i, N ≤ i → i < n / 4 → ∃ k : ℕ, 0 < k ∧ k ≤ i ∧
        dist (T^[i] x) (T^[i] y) ≤ scale (-a) k *
          max (dist (T^[i-k] x) (T^[i-k] y)) (dist (T^[i+k] x) (T^[i+k] y))) :
    PrefixDecay T S p (a / 8) := by
  let C := max 1 (K : ℝ) ^ N * scale a N
  have hc : 0 < C := mul_pos (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _) (scale_pos _ _)
  let D := max 1 (diam (univ : Set X))
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  intro ε he
  have hr : HasRate (fun m => C * scale (-a) m) (-a) := by
    simpa only [zero_add] using (hasRate_const hc).mul (scale_rate (-a))
  filter_upwards [(hr.tendsto_zero (neg_lt_zero.mpr ha)).eventually_lt_const he] with m hm
  filter_upwards [hw, tail_bound ha hD m] with n hn ht
  intro x hx y heq
  let d (i : ℕ) := dist (T^[i] x) (T^[i] y)
  have hf (i : ℕ) (hi : i < N) : d i ≤ C * dist x y * scale (-a) i := by
    have hk := (hlip.iterate i).dist_le_mul x y
    rw [NNReal.coe_pow] at hk
    have hp : (K : ℝ) ^ i ≤ max 1 (K : ℝ) ^ N :=
      (pow_le_pow_left₀ K.coe_nonneg (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) hi.le)
    have hs : 1 ≤ scale a N * scale (-a) i := by
      rw [scale, scale, ← Real.exp_add, Real.one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le : (i:ℝ) ≤ N) ha.le]
    have he := hp.trans (le_mul_of_one_le_right (by positivity : 0 ≤ max 1 (K : ℝ) ^ N) hs)
    refine hk.trans ((mul_le_mul_of_nonneg_right he dist_nonneg).trans_eq ?_)
    unfold C
    ring
  have hb (i : ℕ) (_ : n / 4 ≤ i) : d i ≤ D :=
    (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)).trans
      (le_max_right _ _)
  refine (split_decay ha (mul_nonneg hc.le dist_nonneg) hD.le hf hb (hn x hx y heq) m).trans
    (add_le_add ?_ ht)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hm.le dist_nonneg

end InvariantGraphs.TwoSided.Counting
