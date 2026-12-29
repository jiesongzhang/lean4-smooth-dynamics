module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite sums for signed projective slopes

Normalize the unstable slope by the positive ratio of unstable to center
expansion. The normalized absolute values telescope even when orientations
reverse. For the reverse estimate the errors sum against center products.
For the forward estimate they are paid for by a geometric series measured
from the terminal point. The stable coordinate is estimated independently.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace InvariantGraphs.SlopeSum

variable {n : ℕ} {U V P w d E a : ℕ → ℝ} {C D M r s q θ L dist0 distn : ℝ}

/-- The basic telescope allows unrelated errors at every step. -/
theorem normalized (hp : ∀ i, 0 < P i) (h0 : P 0 = 1)
    (hd : ∀ i < n, |d i| = P (i+1) / P i)
    (he : ∀ i < n, |w (i+1) - d i * w i| ≤ P (i+1) * E i) :
    |(|w n| / P n) - (|w 0|)| ≤ ∑ i ∈ range n, E i := by
  let f := fun i => |w i| / P i
  have hf : f 0 = |w 0| := by simp [f,h0]
  rw [← hf]
  change |f n - f 0| ≤ _
  rw [← sum_range_sub f]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have ha := (abs_abs_sub_abs_le_abs_sub _ _).trans (he i hi')
  have h₁ := hp i
  have h₂ := hp (i+1)
  have hmul : f (i+1) - f i = (|w (i+1)| - |d i * w i|) / P (i+1) := by
    rw [abs_mul, hd i hi']
    unfold f
    field_simp
  rw [hmul, abs_div, abs_of_pos h₂, div_le_iff₀' h₂]
  exact ha

/-- The one-step factor P(i+1)/P(i) cancels at normalization, leaving
exactly the center products V(i). -/
theorem backward (hU : ∀ i, 0 < U i) (hV : ∀ i, 0 < V i)
    (hp : ∀ i, P i = U i / V i) (h0 : P 0 = 1)
    (hd : ∀ i < n, |d i| = P (i+1) / P i)
    (he : ∀ i < n, |w (i+1) - d i * w i| ≤ C * (P (i+1) / P i) * r * U i) :
    |w 0| ≤ |w n| / P n + C * r * ∑ i ∈ range n, V i := by
  have hpos (i : ℕ) : 0 < P i := hp i ▸ div_pos (hU i) (hV i)
  have h := normalized (w := w) (E := fun i => C * r * V i) hpos h0 hd
  rw [mul_sum]
  apply sub_le_iff_le_add'.mp
  apply (abs_sub_le_iff.mp (h ?_)).2
  intro i hi
  refine (he i hi).trans_eq ?_
  have hu := hU i
  have hv := hV i
  rw [hp i]
  field_simp

theorem geometric (n : ℕ) (hq : 0 ≤ q) (hlt : q < 1) :
    ∑ i ∈ range n, q ^ i ≤ 1 / (1-q) := by
  rw [geom_sum_eq hlt.ne,
    show (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1-q) by
      rw [← neg_div_neg_eq]; simp]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hq n)) (sub_nonneg.mpr hlt.le)

/-- A geometric bound on the normalized errors gives a terminal error
independent of the orbit length. -/
theorem forward (hp : ∀ i, 0 < P i) (h0 : P 0 = 1)
    (hd : ∀ i < n, |d i| = P (i+1) / P i)
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hlt : q < 1)
    (he : ∀ i < n, |w (i+1) - d i * w i| ≤
      C * |s| * (P (i+1) / P n) * q ^ (n-1-i)) :
    |w n| ≤ P n * |w 0| + (C / (1-q)) * |s| := by
  have h : |(|w n| / P n) - (|w 0|)| ≤
      ∑ i ∈ range n, (C * |s| / P n) * q ^ (n-1-i) := by
    refine normalized hp h0 hd ?_
    intro i hi
    refine (he i hi).trans_eq ?_
    ring
  rw [← mul_sum, sum_range_reflect (fun i => q ^ i)] at h
  have hn := hp n
  have hsum := h.trans (mul_le_mul_of_nonneg_left (geometric n hq hlt)
    (div_nonneg (mul_nonneg hC (abs_nonneg _)) hn.le))
  refine ((div_le_iff₀' hn).mp (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp hsum).1)).trans_eq ?_
  field_simp

/-- The stable slope at the initial point can be recovered from bounded
slopes at arbitrarily early points, indexed in reverse order. -/
theorem stable_past (hθ : 0 ≤ θ) (hlt : θ < 1) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (hb : ∀ i, |a i| ≤ M) (ha : ∀ i, |a i| ≤ θ * |a (i+1)| + D * r) :
    |a 0| ≤ D / (1-θ) * r := by
  have hp := sub_pos.mpr hlt
  have he : θ * (D / (1-θ) * r) + D * r = D / (1-θ) * r := by
    field_simp
    ring
  have hh (m : ℕ) (i : ℕ) : |a i| ≤ θ ^ m * M + D / (1-θ) * r := by
    induction m generalizing i with
    | zero =>
      rw [pow_zero, one_mul]
      exact (hb i).trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg hD hp.le) hr))
    | succ m ih =>
      refine (ha i).trans ((add_le_add_left
        (mul_le_mul_of_nonneg_left (ih (i+1)) hθ) _).trans_eq ?_)
      rw [mul_add, add_assoc, he, pow_succ']
      ring
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ hlt).mul_const M).add_const
    (D / (1-θ) * r)
  rw [zero_mul, zero_add] at ht
  exact ge_of_tendsto ht (.of_forall fun m => hh m 0)

/-- The initial stable component contributes its contracted size and a
bounded multiple of the forcing. -/
theorem stable_future (hθ : 0 ≤ θ) (hlt : θ < 1) (hD : 0 ≤ D)
    (ha : ∀ i < n, |a (i+1)| ≤ θ * |a i| + D * |s|) :
    |a n| ≤ θ ^ n * |a 0| + D / (1-θ) * |s| := by
  have hp := sub_pos.mpr hlt
  have he : θ * (D / (1-θ) * |s|) + D * |s| = D / (1-θ) * |s| := by
    field_simp
    ring
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hD hp.le) (abs_nonneg _))
  | succ n ih =>
    have hb := ih (fun i hi => ha i (Nat.lt_succ_of_lt hi))
    refine (ha n n.lt_succ_self).trans ((add_le_add_left
      (mul_le_mul_of_nonneg_left hb hθ) _).trans_eq ?_)
    rw [mul_add, add_assoc, he, pow_succ']
    ring

/-- The comparison constant in the upper bound does not depend on the
length of the orbit segment. -/
noncomputable def upperK (L D θ M C : ℝ) : ℝ :=
  L * max (1 + D / (1-θ)) (max M C)

/-- Backward estimate for the initial distance. The stable sequence is
indexed into the past and the unstable one into the future. -/
theorem distance_upper (hU : ∀ i, 0 < U i) (hV : ∀ i, 0 < V i)
    (hp : ∀ i, P i = U i / V i) (h0 : P 0 = 1)
    (hd : ∀ i < n, |d i| = P (i+1) / P i)
    (he : ∀ i < n, |w (i+1) - d i * w i| ≤ C * (P (i+1) / P i) * r * U i)
    (hw : |w n| ≤ M)
    (hθ : 0 ≤ θ) (hlt : θ < 1) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (hb : ∀ i, |a i| ≤ M) (ha : ∀ i, |a i| ≤ θ * |a (i+1)| + D * r)
    (hL : 0 ≤ L) (hcmp : dist0 ≤ L * (r + |a 0| + |w 0|)) :
    dist0 ≤ upperK L D θ M C * (r + 1 / (U n / V n) + r * ∑ i ∈ range n, V i) := by
  let T := max (1 + D / (1-θ)) (max M C)
  have h₁ : 1 + D / (1-θ) ≤ T := le_max_left _ _
  have h₂ : M ≤ T := le_max_of_le_right (le_max_left _ _)
  have h₃ : C ≤ T := le_max_of_le_right (le_max_right _ _)
  have hn : 0 < P n := hp n ▸ div_pos (hU n) (hV n)
  have hsum : 0 ≤ ∑ i ∈ range n, V i := sum_nonneg fun i _ => (hV i).le
  have hs : r + |a 0| ≤ T * r := by
    refine (add_le_add_right (stable_past hθ hlt hD hr hb ha) _).trans ?_
    convert mul_le_mul_of_nonneg_right h₁ hr using 1
    ring
  have hu := (backward hU hV hp h0 hd he).trans (add_le_add
    (div_le_div_of_nonneg_right (hw.trans h₂) hn.le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ hr) hsum))
  refine hcmp.trans ((mul_le_mul_of_nonneg_left (add_le_add hs hu) hL).trans_eq ?_)
  change _ = L * T * _
  rw [← hp n]
  ring

noncomputable def lowerK (L : ℝ) : ℝ := 2 * L ^ 2

noncomputable def lowerB (L D θ C q : ℝ) : ℝ :=
  L * (1 + D / (1-θ) + C / (1-q))

/-- The forward estimate absorbs the stable initial slope whenever its
contraction is no larger than the accumulated unstable-to-center ratio. -/
theorem distance_lower (hU : ∀ i, 0 < U i) (hV : ∀ i, 0 < V i)
    (hp : ∀ i, P i = U i / V i) (h0 : P 0 = 1)
    (hd : ∀ i < n, |d i| = P (i+1) / P i)
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hqlt : q < 1)
    (he : ∀ i < n, |w (i+1) - d i * w i| ≤
      C * |s| * (P (i+1) / P n) * q ^ (n-1-i))
    (hθ : 0 ≤ θ) (hlt : θ < 1) (hD : 0 ≤ D)
    (ha : ∀ i < n, |a (i+1)| ≤ θ * |a i| + D * |s|)
    (hdom : θ ^ n ≤ P n)
    (hL : 0 ≤ L) (ha₀ : |a 0| ≤ L * dist0) (hw₀ : |w 0| ≤ L * dist0)
    (hcmp : distn ≤ L * (|s| + |a n| + |w n|)) :
    distn ≤ lowerK L * (U n / V n) * dist0 + lowerB L D θ C q * |s| := by
  have hpos (i : ℕ) : 0 < P i := hp i ▸ div_pos (hU i) (hV i)
  have hs := (stable_future hθ hlt hD ha).trans (add_le_add_left
    (mul_le_mul hdom ha₀ (abs_nonneg _) (hpos n).le) _)
  have hu := (forward hpos h0 hd hC hq hqlt he).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hw₀ (hpos n).le) _)
  refine hcmp.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add_right hs _) hu) hL).trans_eq ?_)
  rw [← hp n, lowerK, lowerB]
  ring

end InvariantGraphs.SlopeSum
