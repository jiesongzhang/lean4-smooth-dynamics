module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# A backward distance estimate with a local recurrence

The recurrence for distances is available only below a fixed threshold.
First bound its unconstrained solution by a geometric series, then choose
a uniform tail on which the unconstrained solution stays below the
threshold. Backward induction on that tail justifies every use of the
local estimate.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace InvariantGraphs

variable {c u t e C D : ℝ} {i j k : ℕ} {L v : ℕ → ℝ}

/-- Unroll the linear bound from time `j` down to time `i`. -/
private noncomputable def windowEnvelope (D t : ℝ) (v L : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (∏ h ∈ Ico i j, L h) * v j +
    ∑ k ∈ Ico i j, (∏ h ∈ Ico i k, L h) * (D * Real.exp (-t * k))

private theorem windowEnvelope_step (hij : i < j) :
    windowEnvelope D t v L i j =
      L i * windowEnvelope D t v L (i+1) j + D * Real.exp (-t * i) := by
  unfold windowEnvelope
  rw [prod_eq_prod_Ico_succ_bot hij, sum_eq_sum_Ico_succ_bot hij, Ico_self,
    prod_empty, one_mul, mul_add (L i), mul_sum]
  have he : (∑ k ∈ Ico (i+1) j, (∏ h ∈ Ico i k, L h) * (D * Real.exp (-t * k))) =
      ∑ k ∈ Ico (i+1) j, L i * ((∏ h ∈ Ico (i+1) k, L h) * (D * Real.exp (-t * k))) := by
    refine sum_congr rfl fun k hk => ?_
    have hik : i < k := (mem_Ico.mp hk).1
    rw [prod_eq_prod_Ico_succ_bot hik, mul_assoc]
  rw [he]
  ring

/-- Separate the propagated terminal distance from the sum of forcing
terms. The latter is a geometric series starting at time `i`. -/
private theorem windowEnvelope_le (hut : u < t) (hD : 0 < D) (hC : 0 < C)
    (hL : ∀ i < j, 0 < L i)
    (hprod : ∀ i k : ℕ, i ≤ k → k ≤ j →
      ∏ h ∈ Ico i k, L h ≤ C * Real.exp (u * ((k : ℝ) - i) + e * i))
    (hj : v j ≤ 2 * Real.exp (-c * j)) (hij : i ≤ j) :
    windowEnvelope D t v L i j ≤
      2 * C * Real.exp (-(c - u) * j + (e - u) * i) +
      C * D * (1 - Real.exp (u - t))⁻¹ * Real.exp (-(t - e) * i) := by
  unfold windowEnvelope
  refine add_le_add ?_ ?_
  · have hp : 0 ≤ ∏ h ∈ Ico i j, L h :=
      prod_nonneg fun h hh => (hL h (mem_Ico.mp hh).2).le
    refine (mul_le_mul_of_nonneg_left hj hp).trans ?_
    apply (mul_le_mul_of_nonneg_right (hprod i j hij le_rfl) (by positivity :
      0 ≤ 2 * Real.exp (-c * j))).trans_eq
    rw [mul_mul_mul_comm, ← Real.exp_add, mul_comm C 2]
    congr 2
    ring
  · have hr : 0 ≤ Real.exp (u - t) := (Real.exp_pos _).le
    have hr' : Real.exp (u - t) < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr hut)
    have hs : ∑ k ∈ range (j-i), Real.exp (u - t) ^ k ≤ (1 - Real.exp (u - t))⁻¹ := by
      rw [← tsum_geometric_of_lt_one hr hr']
      exact (summable_geometric_of_lt_one hr hr').sum_le_tsum _
        (fun k _ => pow_nonneg hr k)
    rw [sum_Ico_eq_sum_range]
    calc
      _ ≤ C * D * Real.exp (-(t - e) * i) * ∑ k ∈ range (j-i), Real.exp (u - t) ^ k := by
        rw [mul_sum]
        refine sum_le_sum fun k hk => ?_
        have hk' := mem_range.mp hk
        have hp := hprod i (i+k) (by omega) (by omega)
        refine (mul_le_mul_of_nonneg_right hp (by positivity :
          0 ≤ D * Real.exp (-t * ↑(i+k)))).trans_eq ?_
        rw [mul_mul_mul_comm, ← Real.exp_add, ← Real.exp_nat_mul, mul_assoc (C * D),
          ← Real.exp_add, Nat.cast_add]
        congr 2
        ring
      _ ≤ C * D * Real.exp (-(t - e) * i) * (1 - Real.exp (u - t))⁻¹ :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring

/-- The coarse diagonal estimate is enough to certify that each step of
the recursion takes place within the local threshold. -/
private theorem window_diagonal {R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (huc : u < c) (hct : c < t) (hij : i ≤ j) :
    2 * C * Real.exp (-(c - u) * j + (e - u) * i) +
      R * Real.exp (-(t - e) * i) ≤ (2 * C + R) * Real.exp (-(c - e) * i) := by
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_left ?_ hR.le)
  · rw [Real.exp_le_exp]
    have hdiff : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (Nat.cast_le.mpr hij)
    linarith only [mul_le_mul_of_nonneg_right huc.le hdiff]
  · rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hct.le (Nat.cast_nonneg i : 0 ≤ (i : ℝ))]

/-- Distinguish the terminal term, which vanishes for every fixed `i` as
`j` tends to infinity, from the forcing term at the faster rate `t - e`. -/
theorem windowGeometry_refined (hu : 0 < u) (he : 0 < e) (huc : u + e < c)
    (hct : c + e < t) (hD : 0 < D) (hC : 1 ≤ C) :
    ∃ R : ℝ, 0 < R ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      ∀ v L : ℕ → ℝ, (∀ i ≤ j, 0 ≤ v i) → (∀ i < j, 0 < L i) →
      (∀ i k : ℕ, i ≤ k → k ≤ j →
        ∏ h ∈ Ico i k, L h ≤ C * Real.exp (u * ((k : ℝ) - i) + e * i)) →
      (∀ i < j, v (i+1) ≤ δ → v i ≤ L i * v (i+1) + D * Real.exp (-t * i)) →
      v j ≤ 2 * Real.exp (-c * j) →
      ∀ i : ℕ, N ≤ i → i ≤ j → v i ≤
        2 * C * Real.exp (-(c - u) * j + (e - u) * i) + R * Real.exp (-(t - e) * i) := by
  have hC' : 0 < C := by linarith
  have huc' : u < c := by linarith
  have hct' : c < t := by linarith
  have hce : 0 < c - e := by linarith
  have hr : 0 < 1 - Real.exp (u - t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr (huc'.trans hct')))
  let R := C * D * (1 - Real.exp (u - t))⁻¹
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R, hR, ?_⟩
  intro δ hδ
  have hlimit : Tendsto (fun n : ℕ => (2 * C + R) * Real.exp (-(c - e) * n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hce)).const_mul (2 * C + R)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlimit.eventually (gt_mem_nhds hδ))
  refine ⟨N, ?_⟩
  intro j _ v L _ hL hprod hstep hv i hi hij
  have henv (k : ℕ) (hk : k ≤ j) :=
    windowEnvelope_le (huc'.trans hct') hD hC' hL hprod hv hk
  refine le_trans ?_ (henv i hij)
  induction hij using Nat.decreasingInduction with
  | self => simp [windowEnvelope]
  | of_succ i hij ih =>
    have hni : N ≤ i+1 := Nat.le_succ_of_le hi
    have hdiag := window_diagonal (e := e) hC' hR huc' hct' (show i+1 ≤ j from hij)
    have hsmall : v (i+1) ≤ δ :=
      (((ih hni).trans (henv (i+1) hij)).trans hdiag).trans (hN _ hni).le
    rw [windowEnvelope_step hij]
    exact (hstep i hij hsmall).trans
      (add_le_add (mul_le_mul_of_nonneg_left (ih hni) (hL i hij).le) le_rfl)


/-- Uniform control of a reverse distance recursion. The constant is chosen
before the local threshold, the terminal time and both sequences. -/
theorem windowGeometry (hu : 0 < u) (he : 0 < e) (huc : u + e < c)
    (hct : c + e < t) (hD : 0 < D) (hC : 1 ≤ C) :
    ∃ R : ℝ, 0 < R ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      ∀ v L : ℕ → ℝ, (∀ i ≤ j, 0 ≤ v i) → (∀ i < j, 0 < L i) →
      (∀ i k : ℕ, i ≤ k → k ≤ j →
        ∏ h ∈ Ico i k, L h ≤ C * Real.exp (u * ((k : ℝ) - i) + e * i)) →
      (∀ i < j, v (i+1) ≤ δ → v i ≤ L i * v (i+1) + D * Real.exp (-t * i)) →
      v j ≤ 2 * Real.exp (-c * j) →
      ∀ i : ℕ, N ≤ i → i ≤ j → v i ≤ R * Real.exp (-(c - e) * i) := by
  obtain ⟨R, hR, h⟩ := windowGeometry_refined hu he huc hct hD hC
  have hC' : 0 < C := by linarith
  refine ⟨2 * C + R, by positivity, ?_⟩
  intro δ hδ
  obtain ⟨N, hN⟩ := h δ hδ
  refine ⟨N, ?_⟩
  intro j hj v L hv hL hprod hstep hterminal i hi hij
  exact (hN j hj v L hv hL hprod hstep hterminal i hi hij).trans
    (window_diagonal hC' hR (by linarith : u < c) (by linarith : c < t) hij)

/-- When `e ≤ u`, the terminal term tends to zero uniformly over all the
intermediate times. The surviving estimate retains the rate `t - e`. -/
theorem windowGeometry_sharp (hu : 0 < u) (he : 0 < e) (heu : e ≤ u) (huc : u + e < c)
    (hct : c + e < t) (hD : 0 < D) (hC : 1 ≤ C) :
    ∃ R : ℝ, 0 < R ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      ∀ v L : ℕ → ℝ, (∀ i ≤ j, 0 ≤ v i) → (∀ i < j, 0 < L i) →
      (∀ i k : ℕ, i ≤ k → k ≤ j →
        ∏ h ∈ Ico i k, L h ≤ C * Real.exp (u * ((k : ℝ) - i) + e * i)) →
      (∀ i < j, v (i+1) ≤ δ → v i ≤ L i * v (i+1) + D * Real.exp (-t * i)) →
      v j ≤ 2 * Real.exp (-c * j) →
      ∀ i : ℕ, N ≤ i → i ≤ j → v i ≤
        2 * C * Real.exp (-(c - u) * j) + R * Real.exp (-(t - e) * i) := by
  obtain ⟨R, hR, h⟩ := windowGeometry_refined hu he huc hct hD hC
  have hC' : 0 < C := by linarith
  refine ⟨R, hR, ?_⟩
  intro δ hδ
  obtain ⟨N, hN⟩ := h δ hδ
  refine ⟨N, ?_⟩
  intro j hj v L hv hL hprod hstep hterminal i hi hij
  refine (hN j hj v L hv hL hprod hstep hterminal i hi hij).trans ?_
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
  rw [Real.exp_le_exp]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr heu)
    (Nat.cast_nonneg i))

end InvariantGraphs
