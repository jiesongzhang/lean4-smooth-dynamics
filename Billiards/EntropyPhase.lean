module

public import Billiards.OpticsUniform

/-! # The phase-space metric along the optical chain

The paper numbers a block starting at A. Collision 0 occurs at A,
collisions 1 to d+1 occur on the caps, and collision d+2 occurs at B.
The outgoing velocity is recorded in every case. The metric on a product
of normed spaces in Lean is the maximum metric.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Axis E} {ρ : ℝ} {d : ℕ} {x y : ℤ → E}

/-- Collision data of the optical chain with fixed final velocity v. -/
def phase (A : Endpoint e) (B : Endpoint e.opp) (ρ : ℝ) (d : ℕ)
    (x : ℤ → E) (v : E) (i : ℕ) : E × E :=
  if i = 0 then (A.pt, dir (leftLink (A.segment B d) ρ x 0))
  else if i = d + 2 then (B.pt, v)
  else (e.impact ρ x ↑(i-1), -dir (rightLink (A.segment B d) ρ x ↑(i-1)))

variable (A A' : Endpoint e) (B B' : Endpoint e.opp)

theorem phase_stability (hr : |ρ| ≤ (1:ℝ)/1024)
    (hx : Solves (A.segment B d) ρ x) (hy : Solves (A'.segment B' d) ρ y)
    (v : E) (i : ℕ) :
    dist (phase A B ρ d x v i) (phase A' B' ρ d y v i) ≤ 5 * A.error A' B B' := by
  have nonneg := A.error_ge A' B B'
  have est := A.block_estimate A' B B' hr hx hy
  unfold phase
  by_cases start : i = 0
  · rw [ite_eq_left start, ite_eq_left start, Prod.dist_eq, max_le_iff]
    constructor
    · rw [dist_eq_norm]
      have h : ‖A.pt - A'.pt‖ ≤ A.error A' B B' :=
        le_add_of_nonneg_right (norm_nonneg _)
      linarith
    · rw [dist_eq_norm]
      exact (est 0).2.1
  rw [ite_eq_right start, ite_eq_right start]
  by_cases finish : i = d + 2
  · rw [ite_eq_left finish, ite_eq_left finish, Prod.dist_eq, max_le_iff]
    constructor
    · rw [dist_eq_norm]
      have h : ‖B.pt - B'.pt‖ ≤ A.error A' B B' :=
        le_add_of_nonneg_left (norm_nonneg _)
      linarith
    · simp only [dist_self]
      positivity
  rw [ite_eq_right finish, ite_eq_right finish, Prod.dist_eq, max_le_iff]
  constructor
  · rw [dist_eq_norm]
    exact (est ↑(i-1)).1.trans (by linarith)
  · dsimp only
    rw [dist_neg_neg, dist_eq_norm]
    exact (est ↑(i-1)).2.2

/-- The two limiting phases. With zero-based collision indexing, 1 is
the first upper-cap impact. -/
def pole (e : Axis E) (ρ : ℝ) (j : ℕ) : E × E :=
  ((1+ρ) • (e.alt ((j:ℤ)-1)).vec, -(e.alt ((j:ℤ)-1)).vec)

theorem pole_mod (e : Axis E) (ρ : ℝ) (j : ℕ) (h : 0 < j) :
    pole e ρ (j % 2) = ((1+ρ) • (e.alt (↑(j-1))).vec, -(e.alt (↑(j-1))).vec) := by
  have h' : ((↑(j % 2) : ℤ) - 1) % 2 = (↑(j - 1) : ℤ) % 2 := by omega
  simp only [pole, Axis.alt, h']

theorem phase_middle (hr : |ρ| ≤ (1:ℝ)/1024)
    (hx : Solves (A.segment B d) ρ x) (v : E) (i k : ℕ)
    (hi : k + 2 ≤ i) (hj : i + (k + 2) < d + 3) :
    dist (phase A B ρ d x v i) (pole e ρ (i % 2)) ≤ tail k := by
  have a := A.pole_estimate B hr hx (i - 1) k (by omega) (by omega)
  have ht : 0 ≤ tail k := by unfold tail; positivity
  rw [pole_mod e ρ i (by omega), phase, ite_eq_right (by omega : i ≠ 0),
    ite_eq_right (by omega : i ≠ d + 2), Prod.dist_eq, max_le_iff]
  constructor
  · rw [dist_eq_norm]
    exact a.1.trans (by linarith)
  · dsimp only
    rw [dist_neg_neg, dist_eq_norm]
    exact a.2.trans (by linarith)

theorem phase_bounded (hr : |ρ| ≤ (1:ℝ)/1024)
    (hx : Solves (A.segment B d) ρ x) {v : E}
    (ha : ‖A.pt‖ ≤ 2) (hb : ‖B.pt‖ ≤ 2) (hv : ‖v‖ ≤ 1) (i : ℕ) :
    ‖phase A B ρ d x v i‖ ≤ 2 := by
  have vel (w : E) : ‖dir w‖ ≤ 2 := (norm_dir_le w).trans (by norm_num)
  unfold phase
  rw [Prod.norm_def, max_le_iff]
  split
  · exact ⟨ha, vel _⟩
  split
  · exact ⟨hb, hv.trans (by norm_num)⟩
  · have cap (j : ℤ) : ‖e.impact ρ x j‖ ≤ 2 := by
      unfold Axis.impact
      apply (norm_add_le _ _).trans
      rw [(e.alt j).unit, norm_smul, Real.norm_eq_abs]
      linarith [mul_le_mul hr (hx.bound j) (norm_nonneg _) (by norm_num)]
    refine ⟨cap _, ?_⟩
    simpa only [norm_neg] using vel (rightLink (A.segment B d) ρ x ↑(i-1))

end Billiards.Entropy
