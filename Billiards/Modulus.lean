module

public import Billiards.Tail

/-!
# Effective truncation by scale

If the k-th derivative constant times the length of the section is bounded
by 2^b, keeping the scales up to max k (b + n) suffices for error 2⁻ⁿ.
-/

@[expose] public section
noncomputable section
open scoped ContDiff Topology
open Filter
namespace Billiards.Gluing
open Coding

variable {ι : Type*} {B : ι → Beam} {f : ι → ℝ → ℝ}
    {lo hi : ℝ} {M : ℕ} {C : ℕ → ℝ} {l : ι → ℕ}

theorem major_small (C : ℕ → ℝ) (k : ℕ) (D : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M in atTop, major C M k * D < ε := by
  have h : Tendsto (fun M : ℕ ↦ major C M k * D) atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ ((2:ℝ)^2)⁻¹ by norm_num) (by norm_num)
    simpa only [major,pow_mul,inv_pow,div_eq_mul_inv,mul_zero,zero_mul] using
      ((ht.const_mul ((2:ℝ)^(k^2))).const_mul (C k)).mul_const D
  exact h.eventually (gt_mem_nhds he)

theorem choose_depth (C : ℕ → ℝ) (D : ℝ) (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℕ, m ≤ M ∧ ∀ k ≤ 2, major C M k * D < ε := by
  obtain ⟨M,hm,h₀,h₁,h₂⟩ := ((eventually_ge_atTop m).and ((major_small C 0 D he).and
    ((major_small C 1 D he).and (major_small C 2 D he)))).exists
  refine ⟨M,hm,?_⟩
  intro k hk
  interval_cases k <;> assumption

namespace Side
variable (S : Side B f lo hi M C l)
include S

theorem fine_term (k n b : ℕ) (hc : C k * (hi-lo) ≤ 2^b)
    (i : ι) (hi' : max k (b+n) < l i) (x : ℝ) :
    ‖iteratedDeriv k (f i) x‖ ≤ 1 / 2^n := by
  have hr := (B i).pos
  have hr' : (B i).width ≤ hi-lo := by linarith [S.left i,S.right i]
  have ht : (B i).width⁻¹ ≤ 2^(l i) := by
    rw [inv_eq_one_div,div_le_iff₀ hr,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (S.small i)
  have hp : ((B i).width ^ k)⁻¹ ≤ 2^(l i*k) := by
    rw [← inv_pow,pow_mul]
    exact pow_le_pow_left₀ (by positivity) ht k
  refine (S.derivative k i x).trans ?_
  have hc' := (mul_le_mul_of_nonneg_left hr' (S.nonneg k)).trans hc
  have ha := mul_le_mul hc' hp (by positivity) (by positivity)
  refine (div_le_div_of_nonneg_right ha (by positivity)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have h₁ : k ≤ l i := by omega
  have h₂ : b+n ≤ l i := by omega
  have h₃ : 1 ≤ l i := by omega
  nlinarith [Nat.mul_le_mul_left (l i) h₁, Nat.mul_le_mul_left (l i) h₃]

theorem modulus (k n b : ℕ) (hc : C k * (hi-lo) ≤ 2^b)
    (s : Finset ι) (hs : ∀ i, l i ≤ max k (b+n) → i ∈ s) (x : ℝ) :
    ‖iteratedDeriv k (correction f - ∑ i ∈ s, f i) x‖ ≤ 1 / 2^n := by
  classical
  rw [← S.remainder_eq s]
  by_cases h : ∃ i, x ∈ (B i).enlarged
  · obtain ⟨i,hi'⟩ := h
    rw [(S.remainder s).single_norm k i hi']
    split
    · rw [iteratedDeriv_const_zero,norm_zero]
      positivity
    · rename_i hn
      exact S.fine_term k n b hc i (lt_of_not_ge (mt (hs i) hn)) x
  · push Not at h
    rw [(S.remainder s).flat k h,norm_zero]
    positivity

end Side
end Billiards.Gluing
