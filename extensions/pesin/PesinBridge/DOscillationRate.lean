module

public import SmoothDynamicsErgodic.ReturnWindow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Growth rates for the slope estimates in Theorem D

The accumulated center Jacobians need no uniform bound on their ratios.
We sum an exponential majorant at an arbitrary exponent strictly above
the center exponent, including when the latter is zero.
-/

@[expose] public section

open Filter Topology Real

namespace InvariantGraphs.DOscillation

/-- The exponential growth rate of a positive sequence at a single point. -/
structure Rate (J : ℕ → ℝ) (a : ℝ) : Prop where
  pos : ∀ n, 0 < J n
  limit : Tendsto (fun n => log (J n) / (n : ℝ)) atTop (𝓝 a)

namespace Rate

variable {J H : ℕ → ℝ} {a c K η : ℝ}

theorem const (hK : 0 < K) : Rate (fun _ => K) 0 :=
  ⟨fun _ => hK, tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop⟩

theorem div (h : Rate J a) (g : Rate H c) : Rate (fun n => J n / H n) (a - c) := by
  refine ⟨fun n => div_pos (h.pos n) (g.pos n), (h.limit.sub g.limit).congr' ?_⟩
  filter_upwards with n
  rw [log_div (h.pos n).ne' (g.pos n).ne', sub_div]

theorem mul (h : Rate J a) (g : Rate H c) : Rate (fun n => J n * H n) (a + c) := by
  refine ⟨fun n => mul_pos (h.pos n) (g.pos n), (h.limit.add g.limit).congr' ?_⟩
  filter_upwards with n
  rw [log_mul (h.pos n).ne' (g.pos n).ne', add_div]

theorem exp_bound (h : Rate J c) {b : ℝ} (hb : c < b) (hb' : 0 < b) :
    ∃ M > (0 : ℝ), ∀ n : ℕ, J n ≤ M * exp (b * n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((h.limit.eventually_lt_const hb).and (eventually_gt_atTop 0))
  let M := 1 + ∑ i ∈ Finset.range N, J i
  have hM : 1 ≤ M :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (h.pos i).le)
  refine ⟨M, one_pos.trans_le hM, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · have hj : J n ≤ ∑ i ∈ Finset.range N, J i :=
      Finset.single_le_sum (fun i _ => (h.pos i).le) (Finset.mem_range.mpr hn)
    refine hj.trans ((le_add_of_nonneg_left zero_le_one).trans ?_)
    exact le_mul_of_one_le_right (zero_le_one.trans hM) (one_le_exp_iff.mpr (by positivity))
  · have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (hN n hn).2
    exact ((log_lt_iff_lt_exp (h.pos n)).mp ((div_lt_iff₀ hp).mp (hN n hn).1)).le.trans
      (le_mul_of_one_le_left (exp_pos _).le hM)

theorem partial_bound (h : Rate J c) {b : ℝ} (hb : c < b) (hc : 0 ≤ c)
    (hη : 0 < η) :
    ∃ K > (0 : ℝ), ∀ n : ℕ, η + J n + η * (∑ i ∈ Finset.range n, J i) ≤
      K * exp (b * n) := by
  have hb' := hc.trans_lt hb
  obtain ⟨M, hM, hj⟩ := h.exp_bound hb hb'
  have hq := one_lt_exp_iff.mpr hb'
  have hd := sub_pos.mpr hq
  refine ⟨η + M + η * M / (exp b - 1), by positivity, fun n => ?_⟩
  have hs : (∑ i ∈ Finset.range n, J i) ≤ M * (exp (b * n) / (exp b - 1)) := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, M * exp b ^ i := by
        apply Finset.sum_le_sum
        intro i _
        rw [← exp_nat_mul, mul_comm (i : ℝ)]
        exact hj i
      _ = M * ((exp (b * n) - 1) / (exp b - 1)) := by
        rw [← Finset.mul_sum, geom_sum_eq hq.ne', mul_comm b (n : ℝ), exp_nat_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hd.le) hM.le
  calc
    _ ≤ η * exp (b*n) + M * exp (b*n) + η * (M * (exp (b*n) / (exp b - 1))) :=
      add_le_add (add_le_add (le_mul_of_one_le_right hη.le
        (one_le_exp_iff.mpr (by positivity))) (hj n)) (mul_le_mul_of_nonneg_left hs hη.le)
    _ = _ := by ring

/-- The distortion error and the reciprocal expansion combine with no
additional loss in the limiting exponent. -/
theorem accumulated (h : Rate J c) (hc : 0 ≤ c) (hη : 0 < η) :
    Rate (fun n => η + J n + η * (∑ i ∈ Finset.range n, J i)) c := by
  have hs (n : ℕ) : 0 ≤ ∑ i ∈ Finset.range n, J i :=
    Finset.sum_nonneg fun i _ => (h.pos i).le
  have hp (n : ℕ) : 0 < η + J n + η * (∑ i ∈ Finset.range n, J i) :=
    add_pos_of_pos_of_nonneg (add_pos hη (h.pos n)) (mul_nonneg hη.le (hs n))
  refine ⟨hp, tendsto_order.mpr ⟨fun d hd => ?_, fun d hd => ?_⟩⟩
  · filter_upwards [h.limit.eventually_const_lt hd] with n hn
    exact hn.trans_le (div_le_div_of_nonneg_right (log_le_log (h.pos n)
      ((le_add_of_nonneg_left hη.le).trans
        (le_add_of_nonneg_right (mul_nonneg hη.le (hs n))))) (Nat.cast_nonneg _))
  · obtain ⟨b, hb, hb'⟩ := exists_between hd
    obtain ⟨M, hM, hbd⟩ := h.partial_bound hb hc hη
    have ht : Tendsto (fun n : ℕ => log M / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_lt_const (sub_pos.mpr hb'), eventually_gt_atTop 0]
      with n hmn hn
    have hn' := (Nat.cast_pos (α := ℝ)).mpr hn
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (log_le_log (hp n) (hbd n)) hn'.le) ?_
    rw [log_mul hM.ne' (exp_pos _).ne', log_exp, add_div, mul_div_cancel_right₀ _ hn'.ne']
    exact (lt_sub_iff_add_lt).mp hmn

end Rate
end InvariantGraphs.DOscillation
