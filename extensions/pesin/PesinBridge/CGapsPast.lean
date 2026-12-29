import PesinBridge.SlowCone
import PesinBridge.GapPartner
import Mathlib.Topology.Order.IntermediateValue

/-!
# Separation at each sufficiently large depth in a spectral gap

In extended Pesin coordinates an orbit that starts inside the reference
ball and leaves a prescribed exponential window can never reenter.
Connectedness then supplies a point on the window boundary at any
later time. Such a point has remained in the window up to that time.
-/

open Set Metric Filter
open RenormalisationCLT.Pesin.Maldonado

namespace SmoothDynamics.Pesin.GapSequence

variable {du ds : ℕ} {a b K δ t R : ℝ} (S : GapSequence du ds a b K δ)

theorem past_origin (n : ℕ) : S.past 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ i ih =>
    apply (S.F (-((i+1 : ℕ) : ℤ))).injective
    rw [S.past_step, ih, S.zero]

/-- Once an orbit leaves the window, the slow component dominates.
An exit at any time persists to every greater depth. -/
theorem past_exit_persists (ht : Real.exp b + δ ≤ Real.exp t)
    (ha : Real.exp t ≤ Real.exp a - δ) {p : Coord du ds} (hp : ‖p‖ ≤ R)
    {i n : ℕ} (hi : R * Real.exp (-t * i) < ‖S.past p i‖) (hin : i ≤ n) :
    R * Real.exp (-t * n) < ‖S.past p n‖ := by
  induction hin with
  | refl => exact hi
  | @step j _ ih =>
    have hcone : ‖(S.past p j).1‖ ≤ ‖(S.past p j).2‖ := by
      by_contra! h
      have hc := S.tracks_of_cone ht ha (p := p) (q := 0) (n := j)
        (by simpa only [S.past_origin, Prod.fst_zero, Prod.snd_zero, sub_zero] using h.le)
        j le_rfl
      simp only [S.past_origin, Prod.fst_zero, sub_zero] at hc
      exact ih.not_ge (hc.trans (mul_le_mul_of_nonneg_right
        ((norm_fst_le p).trans hp) (Real.exp_pos _).le))
    have h := S.slow_step_bound ht (-((j+1 : ℕ) : ℤ)) (S.past p (j+1)) 0
    rw [S.past_step, S.zero, Prod.snd_zero, sub_zero, sub_zero] at h
    rw [Prod.norm_def, max_eq_right hcone] at ih
    rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add, ← mul_assoc, Real.exp_neg,
      ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), mul_comm _ (Real.exp t)]
    exact ih.trans_le h

/-- A connected family not contained in the exponential window has an
exact boundary point at every sufficiently large depth. -/
theorem eventual_past_boundary (ht : Real.exp b + δ ≤ Real.exp t)
    (ha : Real.exp t ≤ Real.exp a - δ)
    {V : Set (Coord du ds)} (hc : IsPreconnected V) (hz : 0 ∈ V)
    (hp : ∀ p ∈ V, ‖p‖ ≤ R)
    (hout : ∃ p ∈ V, ∃ i : ℕ, R * Real.exp (-t * i) < ‖S.past p i‖) :
    ∀ᶠ n : ℕ in atTop, ∃ q ∈ V,
      (∀ i ≤ n, ‖S.past q i‖ ≤ R * Real.exp (-t * i)) ∧
      ‖S.past q n‖ = R * Real.exp (-t * n) := by
  obtain ⟨p, hV, i, hi⟩ := hout
  filter_upwards [eventually_ge_atTop i] with n hn
  have hleft : ‖S.past 0 n‖ ≤ R * Real.exp (-t * n) := by
    rw [S.past_origin, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans (hp 0 hz)) (Real.exp_pos _).le
  obtain ⟨q, hq, heq⟩ := hc.intermediate_value hz hV (S.continuous_past n).norm.continuousOn
    (show R * Real.exp (-t * n) ∈ Icc ‖S.past 0 n‖ ‖S.past p n‖ from
      ⟨hleft, (S.past_exit_persists ht ha (hp p hV) hi hn).le⟩)
  refine ⟨q, hq, ?_, heq⟩
  intro j hj
  exact le_of_not_gt fun h => (S.past_exit_persists ht ha (hp q hq) h hj).ne heq.symm

end SmoothDynamics.Pesin.GapSequence
