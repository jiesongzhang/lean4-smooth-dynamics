module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite spectrum calculation for Hausdorff dimension and rigidity of invariant graphs

Positive rates are indexed from 1 to q. Functions are defined on all natural numbers,
but the data constrain only the listed indices. The entropy comparison (3.3) is an
explicit argument to the estimates that need it.
-/

namespace InvariantGraphs

open Finset

/-- Spectrum, multiplicities, entropy and dimensions from Sections 2 and 3. -/
structure Spectrum where
  q : ℕ
  k : ℕ
  a : ℝ
  b : ℝ
  rate : ℕ → ℝ
  hBase : ℕ → ℝ
  hUp : ℕ → ℝ
  δBase : ℕ → ℝ
  δUp : ℕ → ℝ
  nBase : ℕ → ℕ
  nUp : ℕ → ℕ
  k_pos : 1 ≤ k
  k_le : k ≤ q
  rate_k : rate k = a
  gap : b < a
  rate_pos : ∀ i, 1 ≤ i → i ≤ q → 0 < rate i
  decreasing : ∀ i j, 1 ≤ i → i < j → j ≤ q → rate j < rate i
  vertical_index : 0 < b → ∃ l, 1 ≤ l ∧ l ≤ q ∧ rate l = b
  same_mult : ∀ i, 1 ≤ i → i ≤ q → b < rate i → nUp i = nBase i
  hBase_zero : hBase 0 = 0
  hUp_zero : hUp 0 = 0
  δBase_zero : δBase 0 = 0
  δUp_zero : δUp 0 = 0
  lyBase : ∀ i, 1 ≤ i → i ≤ q →
    hBase i - hBase (i - 1) = rate i * (δBase i - δBase (i - 1))
  lyUp : ∀ i, 1 ≤ i → i ≤ q →
    hUp i - hUp (i - 1) = rate i * (δUp i - δUp (i - 1))
  up_bound : ∀ i, 1 ≤ i → i ≤ q → δUp i - δUp (i - 1) ≤ (nUp i : ℝ)
  base_bound : ∀ i, 1 ≤ i → i ≤ q → δBase i - δBase (i - 1) ≤ (nBase i : ℝ)
  pesin : hBase q = ∑ j ∈ Icc 1 q, rate j * (nBase j : ℝ)
  full_entropy : hBase q = hUp q

namespace Spectrum

variable (S : Spectrum)

/-- The entropy defect at the i-th fast flag. -/
def defect (i : ℕ) : ℝ := S.hBase i - S.hUp i

/-- The selected loss Δ_a. -/
def loss : ℝ := S.defect S.k

theorem a_pos : 0 < S.a := by
  rw [← S.rate_k]
  exact S.rate_pos S.k S.k_pos S.k_le

theorem defect_zero : S.defect 0 = 0 := by
  rw [defect, S.hBase_zero, S.hUp_zero, sub_zero]

theorem defect_last : S.defect S.q = 0 := sub_eq_zero.mpr S.full_entropy

theorem loss_nonneg (hn : ∀ i, 1 ≤ i → i ≤ S.q → 0 ≤ S.defect i) : 0 ≤ S.loss :=
  hn S.k S.k_pos S.k_le

private theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Icc 1 n, (f i - f (i - 1))) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Nat.add_sub_cancel]
    ring

/-- Equation (2.5) follows from the total Pesin identity and the individual
dimension bounds. No maximality at an intermediate cut is assumed. -/
theorem volume (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ S.q) :
    S.hBase i - S.hBase (i - 1) = S.rate i * (S.nBase i : ℝ) := by
  have h : ∀ j ∈ Icc 1 S.q,
      S.hBase j - S.hBase (j - 1) ≤ S.rate j * (S.nBase j : ℝ) := by
    intro j hj
    obtain ⟨l, u⟩ := mem_Icc.mp hj
    rw [S.lyBase j l u]
    exact mul_le_mul_of_nonneg_left (S.base_bound j l u) (S.rate_pos j l u).le
  apply (sum_eq_sum_iff_of_le h).mp _ i (mem_Icc.mpr ⟨hi, hi'⟩)
  rw [telescope, S.hBase_zero, sub_zero, S.pesin]

/-- The first equality of (4.1), obtained by subtraction in (2.4). -/
theorem dimension_increments :
    S.δUp S.q - S.δBase S.q =
      ∑ i ∈ Icc 1 S.q, (S.defect (i - 1) - S.defect i) / S.rate i := by
  let d := fun i => S.δUp i - S.δBase i
  calc
    _ = ∑ i ∈ Icc 1 S.q, (d i - d (i - 1)) := by
      rw [telescope]
      simp [d, S.δUp_zero, S.δBase_zero]
    _ = _ := by
      refine sum_congr rfl ?_
      intro i hi
      obtain ⟨li, ui⟩ := mem_Icc.mp hi
      apply (eq_div_iff (S.rate_pos i li ui).ne').mpr
      dsimp [d, defect]
      linarith only [S.lyBase i li ui, S.lyUp i li ui]

/-- Summation by parts. The extra summand at q is zero because D_q = 0. -/
theorem summation_by_parts :
    (∑ i ∈ Icc 1 S.q, (S.defect (i - 1) - S.defect i) / S.rate i) =
      ∑ i ∈ Ico 1 S.q, ((S.rate (i + 1))⁻¹ - (S.rate i)⁻¹) * S.defect i := by
  let term := fun i => ((S.rate (i + 1))⁻¹ - (S.rate i)⁻¹) * S.defect i
  let boundary := fun i => (S.rate (i + 1))⁻¹ * S.defect i
  calc
    _ = ∑ i ∈ Icc 1 S.q, (term i - (boundary i - boundary (i - 1))) := by
      refine sum_congr rfl ?_
      intro i hi
      dsimp [term, boundary]
      rw [Nat.sub_add_cancel (mem_Icc.mp hi).1, div_eq_mul_inv]
      ring
    _ = ∑ i ∈ Icc 1 S.q, term i := by
      rw [sum_sub_distrib, telescope]
      simp [boundary, S.defect_zero, S.defect_last]
    _ = _ := by
      rw [← sum_Ico_add_eq_sum_Icc (S.k_pos.trans S.k_le)]
      simp [term, S.defect_last]

/-- Equation (4.1), with a half-open interval ending just before q. -/
theorem dimension_identity :
    S.δUp S.q - S.δBase S.q =
      ∑ i ∈ Ico 1 S.q, ((S.rate (i + 1))⁻¹ - (S.rate i)⁻¹) * S.defect i :=
  S.dimension_increments.trans S.summation_by_parts

theorem weight_nonneg (i : ℕ) (hi : 1 ≤ i) (hi' : i < S.q) :
    0 ≤ (S.rate (i + 1))⁻¹ - (S.rate i)⁻¹ :=
  sub_nonneg.mpr (inv_anti₀ (S.rate_pos (i + 1) (by omega) hi')
    (S.decreasing i (i + 1) hi (Nat.lt_succ_self i) hi').le)

theorem summand_nonneg (hn : ∀ i, 1 ≤ i → i ≤ S.q → 0 ≤ S.defect i)
    (i : ℕ) (hi : i ∈ Ico 1 S.q) :
    0 ≤ ((S.rate (i + 1))⁻¹ - (S.rate i)⁻¹) * S.defect i := by
  obtain ⟨li, ui⟩ := mem_Ico.mp hi
  exact mul_nonneg (S.weight_nonneg i li ui) (hn i li ui.le)

theorem dimension_nonneg (hn : ∀ i, 1 ≤ i → i ≤ S.q → 0 ≤ S.defect i) :
    0 ≤ S.δUp S.q - S.δBase S.q := by
  rw [S.dimension_identity]
  exact sum_nonneg (S.summand_nonneg hn)

/-- Equation (4.2), using coincident multiplicities above b. -/
theorem defect_step (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ S.q) (hb : S.b < S.rate i) :
    S.defect i - S.defect (i - 1) =
        S.rate i * (S.nBase i : ℝ) - (S.hUp i - S.hUp (i - 1)) ∧
    0 ≤ S.defect i - S.defect (i - 1) := by
  have h := mul_le_mul_of_nonneg_left (S.up_bound i hi hi') (S.rate_pos i hi hi').le
  rw [S.same_mult i hi hi' hb, ← S.lyUp i hi hi'] at h
  unfold defect
  constructor <;> linarith only [S.volume i hi hi', h]

/-- The defects are nondecreasing on the part of the spectrum above b. -/
theorem defect_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ S.q)
    (hb : S.b < S.rate j) : S.defect i ≤ S.defect j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have hjb := hb.trans (S.decreasing j (j + 1) (by omega) (by omega) hj)
    have hstep := (S.defect_step (j + 1) (by omega) hj hb).2
    rw [Nat.add_sub_cancel] at hstep
    exact le_trans (ih (by omega) hjb) (sub_nonneg.mp hstep)

/-- If there are no positive vertical exponents, the entire defect profile is zero. -/
theorem defects_vanish (hn : ∀ i, 1 ≤ i → i ≤ S.q → 0 ≤ S.defect i)
    (hb : S.b ≤ 0) (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ S.q) : S.defect i = 0 := by
  have hq : 1 ≤ S.q := S.k_pos.trans S.k_le
  have h := S.defect_mono hi hi' le_rfl (hb.trans_lt (S.rate_pos S.q hq le_rfl))
  rw [S.defect_last] at h
  exact le_antisymm h (hn i hi hi')

theorem loss_zero_of_nonpos (hn : ∀ i, 1 ≤ i → i ≤ S.q → 0 ≤ S.defect i)
    (hb : S.b ≤ 0) : S.loss = 0 :=
  S.defects_vanish hn hb S.k S.k_pos S.k_le

/-- Telescoping lower bound on a block starting at k and ending before l. -/
theorem block_bound (hn : ∀ i, 1 ≤ i → i ≤ S.q → 0 ≤ S.defect i)
    (l : ℕ) (hkl : S.k < l) (hl : l ≤ S.q) (hb : S.b ≤ S.rate l) :
    ((S.rate l)⁻¹ - S.a⁻¹) * S.loss ≤ S.δUp S.q - S.δBase S.q := by
  have hsub : Ico S.k l ⊆ Ico 1 S.q := by
    intro i hi
    obtain ⟨li, ui⟩ := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨S.k_pos.trans li, ui.trans_le hl⟩
  calc
    _ = ∑ i ∈ Ico S.k l, ((S.rate (i + 1))⁻¹ - (S.rate i)⁻¹) * S.loss := by
      rw [← Finset.sum_mul, Finset.sum_Ico_sub (fun i => (S.rate i)⁻¹) hkl.le, S.rate_k]
    _ ≤ ∑ i ∈ Ico S.k l, ((S.rate (i + 1))⁻¹ - (S.rate i)⁻¹) * S.defect i := by
      refine sum_le_sum ?_
      intro i hi
      obtain ⟨li, ui⟩ := mem_Ico.mp hi
      have hip := S.k_pos.trans li
      have hib := hb.trans_lt (S.decreasing i l hip ui hl)
      exact mul_le_mul_of_nonneg_left (S.defect_mono S.k_pos li (ui.le.trans hl) hib)
        (S.weight_nonneg i hip (ui.trans_le hl))
    _ ≤ S.δUp S.q - S.δBase S.q := by
      rw [S.dimension_identity]
      exact sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => S.summand_nonneg hn i hi

/-- The numerical alternative in (1.4), before applying Lemma 3.2. -/
theorem quantitative (hn : ∀ i, 1 ≤ i → i ≤ S.q → 0 ≤ S.defect i)
    (hl : 0 < S.loss) :
    0 < S.b ∧ (S.b⁻¹ - S.a⁻¹) * S.loss ≤ S.δUp S.q - S.δBase S.q := by
  have hb : 0 < S.b := lt_of_not_ge fun h => hl.ne' (S.loss_zero_of_nonpos hn h)
  obtain ⟨l, h₁, h₂, h₃⟩ := S.vertical_index hb
  have hkl : S.k < l := by
    have hlt : S.rate l < S.rate S.k := by rw [h₃, S.rate_k]; exact S.gap
    rcases lt_trichotomy S.k l with h | h | h
    · exact h
    · exact False.elim (hlt.ne (congrArg S.rate h.symm))
    · exact False.elim (hlt.not_ge (S.decreasing l S.k h₁ h S.k_le).le)
  have h := S.block_bound hn l hkl h₂ h₃.ge
  rw [h₃] at h
  exact ⟨hb, h⟩

/-- Maximal entropy in Section 4.2, expressed using the upstairs multiplicities. -/
theorem maximal_of_zero (hl : S.loss = 0) :
    S.hUp S.k = ∑ i ∈ Icc 1 S.k, S.rate i * (S.nUp i : ℝ) := by
  calc
    S.hUp S.k = S.hBase S.k := (sub_eq_zero.mp hl).symm
    _ = ∑ i ∈ Icc 1 S.k, (S.hBase i - S.hBase (i - 1)) := by
      rw [telescope, S.hBase_zero, sub_zero]
    _ = _ := by
      refine sum_congr rfl ?_
      intro i hi
      obtain ⟨li, ui⟩ := mem_Icc.mp hi
      have hiq := ui.trans S.k_le
      have ha : S.a ≤ S.rate i := by
        rcases ui.eq_or_lt with h | h
        · rw [h, S.rate_k]
        · rw [← S.rate_k]
          exact (S.decreasing i S.k li h S.k_le).le
      rw [S.same_mult i li hiq (S.gap.trans_le ha), S.volume i li hiq]

end Spectrum
end InvariantGraphs
