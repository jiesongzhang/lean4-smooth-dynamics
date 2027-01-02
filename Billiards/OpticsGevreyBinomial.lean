module

public import Billiards.OpticsGevreyWeight

@[expose] public section

/-!
# Binomial summability for univariate Gevrey classes

A one-place shift in the factorial weight is convenient for the chain
rule. The sum of the residual binomial powers is uniformly bounded,
since s is strictly larger than one.
-/

noncomputable section

open Finset

namespace Billiards.Optics.Gevrey

theorem two_le_middle (i : ℕ) : 2^i ≤ (2*i).choose i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have he := Nat.choose_symm_half i
    rw [show 2*i.succ = (2*i+1)+1 by omega, Nat.choose_succ_succ',he,pow_succ]
    have hl : 2^i ≤ (2*i+1).choose i := ih.trans (Nat.choose_le_succ (2*i) i)
    omega

theorem choose_lower {i n : ℕ} (hi : i ≤ n) :
    (2:ℝ)^(min i (n-i)) ≤ (n.choose i:ℝ) := by
  have h : 2^(min i (n-i)) ≤ n.choose i := by
    rcases le_total i (n-i) with e|e
    · rw [min_eq_left e]
      exact (two_le_middle i).trans (Nat.choose_le_choose i (by omega))
    · rw [min_eq_right e,← Nat.choose_symm hi]
      exact (two_le_middle _).trans (Nat.choose_le_choose _ (by omega))
  exact_mod_cast h

def bin (s : ℝ) (n i : ℕ) := (n.choose i:ℝ)^(1-s)

def budget (s : ℝ) := 2 / (1-(2:ℝ)^(1-s))

theorem bin_nonneg (s : ℝ) (n i : ℕ) : 0 ≤ bin s n i := by unfold bin; positivity

theorem budget_pos {s : ℝ} (hs : 1 < s) : 0 < budget s := by
  have hh := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2)
    (by linarith : 1-s < 0)
  exact div_pos (by norm_num) (sub_pos.mpr hh)

theorem bin_sum {s : ℝ} (hs : 1 < s) (n : ℕ) :
    ∑ i ∈ range (n+1), bin s n i ≤ budget s := by
  let q := (2:ℝ)^(1-s)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ha (m : ℕ) : ((2:ℝ)^m)^(1-s) = q^m := by
    rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]
  have hb (i : ℕ) (hi : i ∈ range (n+1)) : bin s n i ≤ q^i + q^(n-i) := by
    have he := choose_lower (Nat.lt_succ_iff.mp (mem_range.mp hi))
    have hu := Real.rpow_le_rpow_of_nonpos (by positivity) he (by linarith : 1-s ≤ 0)
    rw [ha] at hu
    rcases le_total i (n-i) with h|h
    · rw [min_eq_left h] at hu
      exact hu.trans (le_add_of_nonneg_right (by positivity))
    · rw [min_eq_right h] at hu
      exact hu.trans (le_add_of_nonneg_left (by positivity))
  refine (sum_le_sum hb).trans ?_
  have he : ∑ i ∈ range (n+1), q^(n-i) = ∑ i ∈ range (n+1), q^i := by
    simpa using sum_range_reflect (fun i => q^i) (n+1)
  rw [sum_add_distrib,he]
  have hm := sum_le_hasSum
    (range (n+1)) (fun _ _ => by positivity) (hasSum_geometric_of_lt_one hq.le hq')
  change _ ≤ 2/(1-q)
  rw [div_eq_mul_inv,two_mul]
  exact add_le_add hm hm

def fac (s : ℝ) (n : ℕ) := (n.factorial:ℝ)^s

theorem fac_pos (s : ℝ) (n : ℕ) : 0 < fac s n := by unfold fac; positivity

theorem shifted_fac {s : ℝ} (hs : 1 < s) (k : ℕ) {n i : ℕ} (hi : i ≤ n) :
    (n.choose i:ℝ)*fac s (k+i)*fac s (n-i) ≤ bin s n i*fac s (k+n) := by
  have hu : n.choose i ≤ (k+n).choose (k+i) := by
    rw [← Nat.choose_symm hi,← Nat.choose_symm (by omega : k+i ≤ k+n),
      show k+n-(k+i) = n-i by omega]
    exact Nat.choose_le_choose _ (by omega)
  have hv : n.choose i * (k+i).factorial * (n-i).factorial ≤ (k+n).factorial := by
    have hx := Nat.choose_mul_factorial_mul_factorial (by omega : k+i ≤ k+n)
    rw [show k+n-(k+i) = n-i by omega] at hx
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)).trans_eq hx
  have h₁ : (n.choose i:ℝ) * (k+i).factorial * (n-i).factorial ≤ ((k+n).factorial:ℝ) := by
    exact_mod_cast hv
  have h₂ : 0 < (n.choose i:ℝ) := by exact_mod_cast Nat.choose_pos hi
  have h₃ := Real.rpow_le_rpow (by positivity) h₁ (by linarith : 0 ≤ s)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)] at h₃
  unfold bin fac
  rw [Real.rpow_sub h₂,Real.rpow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ h₂.le)
  exact le_of_eq (by ring)

end Billiards.Optics.Gevrey
