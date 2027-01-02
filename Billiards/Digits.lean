module

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Tactic

/-!
# Fixed-coordinate tapes (§2.1)

The enumeration starts at zero. The paper's j(k) is idx k + 1.
Even digits leave a full gap between consecutive children.
The transition table plays no role in these formulas.
-/
@[expose] public section
noncomputable section
namespace Billiards.Coding

def idx (k : ℤ) : ℕ :=
  if k < 0 then 2 * k.natAbs - 1 else 2 * k.natAbs

def cell (n : ℕ) : ℤ :=
  if n % 2 = 0 then ↑(n / 2) else -↑((n + 1) / 2)

@[simp] theorem idx_cell (n : ℕ) : idx (cell n) = n := by
  unfold idx cell
  split_ifs <;> omega

@[simp] theorem cell_idx (k : ℤ) : cell (idx k) = k := by
  unfold cell idx
  split_ifs <;> omega

theorem abs_le_idx (k : ℤ) : k.natAbs ≤ idx k := by
  unfold idx
  split <;> omega

theorem idx_le (k : ℤ) : idx k ≤ 2*k.natAbs := by
  unfold idx
  split <;> omega

theorem cell_in_window {n L : ℕ} (h : n < 2*L+1) : (cell n).natAbs ≤ L := by
  unfold cell
  split <;> omega

theorem idx_next {k l : ℤ} (h : |l-k| ≤ 1) :
    idx l ≤ idx k + 2 ∧ idx k ≤ idx l + 2 := by
  rw [abs_le] at h
  unfold idx
  split_ifs <;> omega

structure Alphabet (A : Type) where
  width : ℕ
  base : ℕ
  digit : A ↪ Fin width
  proper : 1 < base
  large : 2*width ≤ base

namespace Alphabet
variable {A : Type} (D : Alphabet A)

theorem base_gt : 1 < (D.base : ℝ) := by exact_mod_cast D.proper

def double (a : A) : Fin D.base :=
  ⟨2 * (D.digit a).val, by
    have := (D.digit a).isLt
    have := D.large
    omega⟩

def digits (t : ℤ → A) (n : ℕ) : Fin D.base := D.double (t (cell n))

theorem digits_eq (t u : ℤ → A) (n : ℕ) :
    D.digits t n = D.digits u n ↔ t (cell n) = u (cell n) := by
  rw [Fin.ext_iff]
  change 2 * (D.digit (t (cell n))).val = 2 * (D.digit (u (cell n))).val ↔ _
  constructor
  · intro h
    apply D.digit.injective
    exact Fin.ext (by omega)
  · intro h
    rw [h]

def tape (t : ℤ → A) : ℝ := Real.ofDigits (D.digits t)

theorem tape_mem (t : ℤ → A) : D.tape t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

def size (n : ℕ) : ℝ := ((D.base : ℝ) ^ n)⁻¹

theorem size_pos (n : ℕ) : 0 < D.size n := by
  have := D.base_gt
  unfold size
  positivity

theorem size_anti {m n : ℕ} (h : m ≤ n) : D.size n ≤ D.size m := by
  have hb := D.base_gt
  unfold size
  rw [inv_eq_one_div, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hb.le h)

def left (t : ℤ → A) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, Real.ofDigitsTerm (D.digits t) i

def tail (t : ℤ → A) (n : ℕ) : ℝ :=
  Real.ofDigits fun i ↦ D.digits t (i + n)

theorem split_tape (t : ℤ → A) (n : ℕ) :
    D.tape t = D.left t n + D.size n * D.tail t n :=
  Real.ofDigits_eq_sum_add_ofDigits _ _

theorem tail_mem (t : ℤ → A) (n : ℕ) : D.tail t n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

theorem cylinder_mem (t : ℤ → A) (n : ℕ) :
    D.tape t ∈ Set.Icc (D.left t n) (D.left t n + D.size n) := by
  rw [D.split_tape t n]
  have h := D.tail_mem t n
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (D.size_pos n).le h.1)
  · exact add_le_add_right (mul_le_of_le_one_right (D.size_pos n).le h.2) _

theorem left_eq {t u : ℤ → A} {n : ℕ} (h : ∀ i < n, t (cell i) = u (cell i)) :
    D.left t n = D.left u n := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Real.ofDigitsTerm, Real.ofDigitsTerm, (D.digits_eq t u i).mpr (h i (Finset.mem_range.mp hi))]

theorem left_le {m n : ℕ} (t : ℤ → A) (h : m ≤ n) : D.left t m ≤ D.left t n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun _ _ _ ↦ Real.ofDigitsTerm_nonneg)

theorem right_le {m n : ℕ} (t : ℤ → A) (h : m ≤ n) :
    D.left t n + D.size n ≤ D.left t m + D.size m := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    refine le_trans ?_ ih
    have hterm := Real.ofDigitsTerm_le (digits := D.digits t) (n := n)
    have hb := D.base_gt
    have hsize : D.size n = (D.base : ℝ) * D.size (n + 1) := by
      unfold size
      rw [pow_succ]
      field_simp
    unfold left
    rw [Finset.sum_range_succ, hsize]
    change Real.ofDigitsTerm (D.digits t) n ≤ ((D.base : ℝ) - 1) * D.size (n+1) at hterm
    linarith

/-- Distinct incomparable prefixes have a full gap. -/
theorem gap_of_first_diff {t u : ℤ → A} {m n i : ℕ}
    (hm : i < m) (hn : i < n) (h : ∀ j < i, t (cell j) = u (cell j))
    (hlt : (D.digit (t (cell i))).val < (D.digit (u (cell i))).val) :
    D.left t m + D.size m + max (D.size m) (D.size n) ≤ D.left u n := by
  have h₁ := D.right_le t (show i+1 ≤ m from hm)
  have h₂ := D.left_le u (show i+1 ≤ n from hn)
  have h₃ := max_le (D.size_anti (show i+1 ≤ m from hm)) (D.size_anti (show i+1 ≤ n from hn))
  have hd : (D.digits t i).val + 2 ≤ (D.digits u i).val := by
    change 2 * (D.digit (t (cell i))).val + 2 ≤ 2 * (D.digit (u (cell i))).val
    omega
  have hd' : ((D.digits t i).val : ℝ) + 2 ≤ ((D.digits u i).val : ℝ) := by exact_mod_cast hd
  have hc : D.left t (i+1) + D.size (i+1) + D.size (i+1) ≤ D.left u (i+1) := by
    have eq := D.left_eq h
    unfold left at eq ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, eq]
    have hmul := mul_le_mul_of_nonneg_right hd' (D.size_pos (i+1)).le
    unfold Real.ofDigitsTerm
    unfold size at hmul ⊢
    linarith
  linarith

theorem gap {t u : ℤ → A} {m n : ℕ}
    (h : ∃ i, i < min m n ∧ t (cell i) ≠ u (cell i)) :
    D.left t m + D.size m + max (D.size m) (D.size n) ≤ D.left u n ∨
    D.left u n + D.size n + max (D.size n) (D.size m) ≤ D.left t m := by
  classical
  let i := Nat.find h
  have hi : i < min m n ∧ t (cell i) ≠ u (cell i) := Nat.find_spec h
  obtain ⟨hm,hn⟩ := lt_min_iff.mp hi.1
  have he : ∀ j < i, t (cell j) = u (cell j) := by
    intro j hj
    by_contra hne
    exact Nat.find_min h hj ⟨lt_trans hj hi.1,hne⟩
  have hnq : (D.digit (t (cell i))).val ≠ (D.digit (u (cell i))).val :=
    fun eq ↦ hi.2 (D.digit.injective (Fin.ext eq))
  rcases lt_or_gt_of_ne hnq with hlt|hgt
  · exact Or.inl (D.gap_of_first_diff hm hn he hlt)
  · exact Or.inr (D.gap_of_first_diff hn hm (fun j hj ↦ (he j hj).symm) hgt)

theorem tape_injective : Function.Injective D.tape := by
  intro t u eq
  funext k
  by_contra hn
  let n := idx k + 1
  have ht := D.cylinder_mem t n
  have hu := D.cylinder_mem u n
  have h := D.gap (t := t) (u := u) (m := n) (n := n)
    ⟨idx k, by simp [n], by simpa using hn⟩
  rw [max_self] at h
  rcases h with h|h <;> linarith [ht.1,ht.2,hu.1,hu.2,D.size_pos n]

theorem tape_tail (t u : ℤ → A) (L : ℕ)
    (h : ∀ k : ℤ, k.natAbs ≤ L → t k = u k) :
    |D.tape t - D.tape u| ≤ D.size (2*L+1) := by
  apply Real.abs_ofDigits_sub_ofDigits_le
  exact fun i hi ↦ (D.digits_eq t u i).mpr (h _ (cell_in_window hi))

theorem continuous_tape [TopologicalSpace A] [DiscreteTopology A] :
    Continuous D.tape := by
  apply Real.continuous_ofDigits.comp
  exact continuous_pi fun i ↦
    (continuous_of_discreteTopology (f := D.double)).comp (continuous_apply (cell i))

end Alphabet
end Billiards.Coding
