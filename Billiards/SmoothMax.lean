module

public import Billiards.Rounding

/-! # A fourfold maximum with exact level-one contacts -/

@[expose] public section
noncomputable section
namespace Billiards.Rounding
open Real

def gap := (1 - exp (-(1:ℝ)/20))/4

theorem gap_pos : 0 < gap := by
  unfold gap
  have := Real.exp_lt_one_iff.mpr (by norm_num : -(1:ℝ)/20 < 0)
  linarith

def merge (a b c d : ℝ) :=
  smoothMax gap (smoothMax gap a b) (smoothMax gap c d)

theorem merge_lower (a b c d : ℝ) :
    max (max a b) (max c d) ≤ merge a b c d :=
  (max_le_max (bounds gap_pos a b).1 (bounds gap_pos c d).1).trans
    (bounds gap_pos _ _).1

theorem merge_lt {a b c d : ℝ} (ha : a ≤ -1/20) (hb : b ≤ -1/20)
    (hc : c ≤ -1/20) (hd : d ≤ -1/20) : merge (exp a) (exp b) (exp c) (exp d) < 1 := by
  have h₁ := (bounds gap_pos (exp a) (exp b)).2.trans
    (add_le_add_left (max_le (exp_le_exp.mpr ha) (exp_le_exp.mpr hb)) gap)
  have h₂ := (bounds gap_pos (exp c) (exp d)).2.trans
    (add_le_add_left (max_le (exp_le_exp.mpr hc) (exp_le_exp.mpr hd)) gap)
  have h₃ := (bounds gap_pos (smoothMax gap (exp a) (exp b)) (smoothMax gap (exp c) (exp d))).2
  unfold merge
  have h := gap_pos
  have he : exp (-(1:ℝ)/20) + 4*gap = 1 := by unfold gap; ring
  linarith [max_le h₁ h₂]

theorem merge_one {a b c d : ℝ}
    (h : (a = 0 ∧ b ≤ -1/20 ∧ c ≤ -1/20 ∧ d ≤ -1/20) ∨
         (a ≤ -1/20 ∧ b = 0 ∧ c ≤ -1/20 ∧ d ≤ -1/20) ∨
         (a ≤ -1/20 ∧ b ≤ -1/20 ∧ c = 0 ∧ d ≤ -1/20) ∨
         (a ≤ -1/20 ∧ b ≤ -1/20 ∧ c ≤ -1/20 ∧ d = 0)) :
    merge (exp a) (exp b) (exp c) (exp d) = 1 := by
  have hp := gap_pos
  have he : exp (-(1:ℝ)/20) + 4*gap = 1 := by unfold gap; ring
  have small {x : ℝ} (hx : x ≤ -1/20) : exp x + gap ≤ 1 := by
    linarith [exp_le_exp.mpr hx]
  have pair {x y : ℝ} (hx : x ≤ -1/20) (hy : y ≤ -1/20) :
      smoothMax gap (exp x) (exp y) + gap ≤ 1 := by
    have hh := max_le (exp_le_exp.mpr hx) (exp_le_exp.mpr hy)
    linarith [(bounds gap_pos (exp x) (exp y)).2]
  unfold merge
  rcases h with ⟨rfl,hb,hc,hd⟩|⟨ha,rfl,hc,hd⟩|⟨ha,hb,rfl,hd⟩|⟨ha,hb,hc,rfl⟩
  · rw [exp_zero,left hp (small hb),left hp (pair hc hd)]
  · rw [exp_zero,right hp (small ha),left hp (pair hc hd)]
  · rw [exp_zero,left hp (small hd),right hp (pair ha hb)]
  · rw [exp_zero,right hp (small hc),right hp (pair ha hb)]

end Billiards.Rounding
