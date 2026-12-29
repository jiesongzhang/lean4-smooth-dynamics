module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Uniform oscillation of an invariant scalar graph along a minimal flow

Let E be the expanding translation flow with multiplier a. If the graph
has one secant with slope greater than L/(a-c), where L bounds the forcing
along the flow, that excess propagates backwards. On a compact space with
dense translation orbits, a bounded translation from any point reaches
the open set exhibiting the excess. This gives the same lower estimate
at every point and every small scale, with no measure hypothesis.
-/

@[expose] public section

open Real Set

namespace InvariantGraphs

variable {X : Type*} {T : X → X} {E : ℝ → X → X} {u ψ : X → ℝ} {c a L δ : ℝ}

/-- The excess over the critical linear slope cannot grow faster than c. -/
theorem scalar_excess (hc : 1 < c) (ha : c < a)
    (hE : ∀ t x, T (E t x) = E (a*t) (T x)) (hu : ∀ x, u (T x) = c * u x + ψ x)
    (hψ : ∀ t x, |ψ (E t x) - ψ x| ≤ L * |t|) (x : X) (t : ℝ) (n : ℕ) :
    |u (E (a^n*t) (T^[n] x)) - u (T^[n] x)| - L / (a-c) * |a^n*t| ≤
      c^n * (|u (E t x) - u x| - L / (a-c) * |t|) := by
  have hcp := zero_lt_one.trans hc
  have hap := hcp.trans ha
  have hstep (y : X) (s : ℝ) :
      |u (E (a*s) (T y)) - u (T y)| - L / (a-c) * |a*s| ≤
        c * (|u (E s y) - u y| - L / (a-c) * |s|) := by
    have H := (abs_add_le (c * (u (E s y) - u y)) (ψ (E s y) - ψ y)).trans
      (add_le_add le_rfl (hψ s y))
    rw [abs_mul, abs_of_pos hcp] at H
    rw [← hE, hu, hu, abs_mul a s, abs_of_pos hap,
      show c * u (E s y) + ψ (E s y) - (c * u y + ψ y) =
        c * (u (E s y) - u y) + (ψ (E s y) - ψ y) by ring]
    linarith only [H, congrArg (· * |s|) (div_mul_cancel₀ L (sub_pos.mpr ha).ne')]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ' a, pow_succ' c, mul_assoc a, mul_assoc c]
    exact (hstep _ _).trans (mul_le_mul_of_nonneg_left ih hcp.le)

variable [TopologicalSpace X] [CompactSpace X]

/-- A uniform bound on the time needed to hit an open target, allowing
both signs of the flow parameter. -/
theorem bounded_hit_of_dense (hcE : ∀ t, Continuous (E t))
    (hd : ∀ x, DenseRange (fun t => E t x)) {U : Set X} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : X, ∃ s : ℝ, |s| ≤ B ∧ E s x ∈ U := by
  let V := fun t => E t ⁻¹' U
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover V (fun t => ho.preimage (hcE t))
    (fun x _ => mem_iUnion.mpr ((hd x).exists_mem_open ho hn))
  obtain ⟨C, hC⟩ := (S.finite_toSet.image (fun t => |t|)).bddAbove
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro x
  obtain ⟨s, hs, hu⟩ := mem_iUnion₂.mp (hS (mem_univ x))
  exact ⟨s, (hC (mem_image_of_mem _ hs)).trans (le_max_right _ _), hu⟩

/-- At the chosen scale we find two nearby points with a definite
separation of their graph values. At least one is far from the center. -/
theorem scalar_lower_discrete (hc : 1 < c) (ha : c < a)
    (hE : ∀ t x, T (E t x) = E (a*t) (T x)) (hu : ∀ x, u (T x) = c * u x + ψ x)
    (hψ : ∀ t x, |ψ (E t x) - ψ x| ≤ L * |t|) (hcE : ∀ t, Continuous (E t))
    (hcu : Continuous u) (hL : 0 ≤ L)
    (hw : ∃ y, L / (a-c) * |δ| < |u (E δ y) - u y|)
    (hadd : ∀ t s x, E t (E s x) = E (t+s) x)
    (hd : ∀ x, DenseRange (fun t => E t x)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ b : ℝ, 0 < b ∧ ∀ x : X, ∀ n : ℕ, ∃ t : ℝ,
      |t| ≤ D * a⁻¹ ^ n ∧ b * c⁻¹ ^ n ≤ |u (E t x) - u x| := by
  obtain ⟨y, hy⟩ := hw
  obtain ⟨b, hb, hby⟩ := exists_between (half_pos (sub_pos.mpr hy))
  let U := {z | 2*b < |u (E δ z) - u z| - L / (a-c) * |δ|}
  have ho : IsOpen U :=
    isOpen_lt continuous_const (((hcu.comp (hcE δ)).sub hcu).abs.sub continuous_const)
  have hn : U.Nonempty := ⟨y, by unfold U; simp only [mem_ofPred_eq]; linarith only [hby]⟩
  obtain ⟨B, hB, hhit⟩ := bounded_hit_of_dense hcE hd ho hn
  let D := |δ| + B + 1
  have hD : 1 ≤ D := le_add_of_nonneg_left (by positivity)
  have hcp := zero_lt_one.trans hc
  have hap := hcp.trans ha
  refine ⟨D, hD, b, hb, ?_⟩
  intro x n
  obtain ⟨s, hs, hU⟩ := hhit (T^[n] x)
  let v := a⁻¹ ^ n * s
  let w := a⁻¹ ^ n * δ
  have hscale (z : ℝ) : a^n * (a⁻¹ ^ n * z) = z := by
    rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero n hap.ne'), one_mul]
  have hT (t : ℝ) : T^[n] (E t x) = E (a^n*t) (T^[n] x) := by
    clear hU hscale
    induction n with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', ih, hE, pow_succ', mul_assoc,
        Function.iterate_succ_apply']
  have h := scalar_excess hc ha hE hu hψ (E v x) w n
  rw [hT, hscale s, hscale δ, hadd w v x] at h
  have hu' : 2*b < c^n * |u (E (w+v) x) - u (E v x)| :=
    (lt_of_lt_of_le hU h).trans_le (mul_le_mul_of_nonneg_left
      (sub_le_self _ (mul_nonneg (div_nonneg hL (sub_pos.mpr ha).le) (abs_nonneg _)))
      (pow_pos hcp _).le)
  have hsep : 2*b * c⁻¹ ^ n < |u (E (w+v) x) - u (E v x)| := by
    rw [inv_pow, ← div_eq_mul_inv, div_lt_iff₀' (pow_pos hcp n)]
    exact hu'
  have hs' : |v| ≤ B * a⁻¹ ^ n := by
    rw [mul_comm B]
    unfold v
    rw [abs_mul, abs_of_pos (by positivity : 0 < a⁻¹ ^ n)]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have hw' : |w| = |δ| * a⁻¹ ^ n := by
    unfold w
    rw [abs_mul, abs_of_pos (by positivity : 0 < a⁻¹ ^ n), mul_comm]
  rcases le_or_gt (b * c⁻¹ ^ n) |u (E v x) - u x| with h₁ | h₁
  · exact ⟨v, hs'.trans (mul_le_mul_of_nonneg_right
      (by unfold D; linarith only [abs_nonneg δ]) (by positivity)), h₁⟩
  refine ⟨w+v, ?_, ?_⟩
  · refine (abs_add_le _ _).trans ((add_le_add hw'.le hs').trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  · linarith only [h₁, hsep, abs_sub_le (u (E (w+v) x)) (u x) (u (E v x)),
      abs_sub_comm (u x) (u (E v x))]

/-- A nonzero excess at a single translated pair forces a uniform
lower oscillation bound at the exact critical exponent. -/
theorem scalar_lower (hc : 1 < c) (ha : c < a)
    (hE : ∀ t x, T (E t x) = E (a*t) (T x)) (hu : ∀ x, u (T x) = c * u x + ψ x)
    (hψ : ∀ t x, |ψ (E t x) - ψ x| ≤ L * |t|) (hcE : ∀ t, Continuous (E t))
    (hcu : Continuous u) (hL : 0 ≤ L)
    (hw : ∃ y, L / (a-c) * |δ| < |u (E δ y) - u y|)
    (hadd : ∀ t s x, E t (E s x) = E (t+s) x)
    (hd : ∀ x, DenseRange (fun t => E t x)) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ t : ℝ,
      |t| < r ∧ K * r ^ (log c / log a) ≤ |u (E t x) - u x| := by
  obtain ⟨D, hD, b, hb, hstep⟩ :=
    scalar_lower_discrete hc ha hE hu hψ hcE hcu hL hw hadd hd
  have hcp := zero_lt_one.trans hc
  have hap := hcp.trans ha
  have hDp := zero_lt_one.trans_le hD
  let p := log c / log a
  have hp : 0 < p := div_pos (log_pos hc) (log_pos (hc.trans ha))
  refine ⟨b * c⁻¹ / D ^ p, by positivity, ?_⟩
  intro x r hr hr'
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one (div_pos hr hDp)
    ((div_le_one hDp).mpr (hr'.trans hD)) (inv_pos.mpr hap) (inv_lt_one_of_one_lt₀ (hc.trans ha))
  obtain ⟨t, ht, h⟩ := hstep x (n+1)
  refine ⟨t, ht.trans_lt ((lt_div_iff₀' hDp).mp hn), le_trans ?_ h⟩
  have hpow : (a⁻¹ ^ n) ^ p = c⁻¹ ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.mpr hap).le, mul_comm,
      Real.rpow_mul (inv_pos.mpr hap).le, Real.rpow_natCast, Real.inv_rpow hap.le,
      Real.rpow_def_of_pos hap, show log a * p = log c from
        mul_div_cancel₀ _ (log_pos (hc.trans ha)).ne', exp_log hcp]
  have hm := rpow_le_rpow (div_pos hr hDp).le hn' hp.le
  rw [hpow] at hm
  calc
    _ = b * c⁻¹ * (r / D) ^ p := by
      rw [Real.div_rpow hr.le hDp.le]
      change b * c⁻¹ / D ^ p * r ^ p = _
      ring
    _ ≤ b * c⁻¹ * c⁻¹ ^ n := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by rw [pow_succ' c⁻¹, mul_assoc]

end InvariantGraphs
