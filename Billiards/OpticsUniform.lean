module

public import Billiards.OpticsPath
public import Billiards.OpticsStability

@[expose] public section

/-!
# Uniform continuity constants for the complete collision blocks

The estimate in §6 requires comparing paths of equal length with different
endpoints. There is no factor depending on the number of caps. Each impact
moves by at most 1/16 of the sum of the endpoint errors and each velocity
by at most five times this sum.
-/

noncomputable section
namespace Billiards.Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ρ δ : ℝ} {x y x' y' a b : E}

theorem chord_stability (hr : |ρ| ≤ (1:ℝ)/1024) (ha : 1 ≤ ‖a‖)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) (hy' : ‖y'‖ ≤ 1)
    (h : ‖a-b‖ ≤ δ) (h₁ : ‖x-x'‖ ≤ 64 * δ) (h₂ : ‖y-y'‖ ≤ 64 * δ) :
    ‖dir (chord ρ a x y) - dir (chord ρ b x' y')‖ ≤ 5 * δ := by
  have ht := norm_sub_le_norm_sub_add_norm_sub (dir (chord ρ a x y))
    (dir (chord ρ a x' y')) (dir (chord ρ b x' y'))
  linarith [chord_dir_dist hr ha hx hy h₁ h₂, chord_move_base hr ha hx' hy' h,
    show 0 ≤ δ from (norm_nonneg _).trans h]

variable {S T : ℤ → Site E} {X Y : ℤ → E}

theorem Solves.left_stability (hx : Solves S ρ X) (hy : Solves T ρ Y)
    (hr : |ρ| ≤ (1:ℝ)/1024) (h : ∀ i, CloseSites δ (S i) (T i))
    (i : ℤ) :
    ‖dir (leftLink S ρ X i) - dir (leftLink T ρ Y i)‖ ≤ 5 * δ := by
  unfold leftLink
  rw [(h i).prev_eq]
  exact chord_stability hr (S i).row.leftLength (hx.bound i) (pick_bound _ (hx.bound _))
    (hy.bound i) (pick_bound _ (hy.bound _)) (h i).left
    (hx.stability hy hr h i) (pick_diff _ (hx.stability hy hr h (i-1)))

theorem Solves.right_stability (hx : Solves S ρ X) (hy : Solves T ρ Y)
    (hr : |ρ| ≤ (1:ℝ)/1024) (h : ∀ i, CloseSites δ (S i) (T i))
    (i : ℤ) :
    ‖dir (rightLink S ρ X i) - dir (rightLink T ρ Y i)‖ ≤ 5 * δ := by
  unfold rightLink
  rw [(h i).next_eq]
  exact chord_stability hr (S i).row.rightLength (hx.bound i) (pick_bound _ (hx.bound _))
    (hy.bound i) (pick_bound _ (hy.bound _)) (h i).right
    (hx.stability hy hr h i) (pick_diff _ (hx.stability hy hr h (i+1)))

theorem Solves.impact_stability (hx : Solves S ρ X) (hy : Solves T ρ Y)
    (hr : |ρ| ≤ (1:ℝ)/1024) (h : ∀ i, CloseSites δ (S i) (T i))
    (e : Axis E) (i : ℤ) : ‖e.impact ρ X i - e.impact ρ Y i‖ ≤ δ/16 := by
  unfold Axis.impact
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ (1:ℝ)/1024 * (64 * δ) :=
      mul_le_mul hr (hx.stability hy hr h i) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

namespace Endpoint

variable {e : Axis E} (A A' : Endpoint e) (B B' : Endpoint e.opp)

/-- Product metric in the two endpoint positions. -/
def error : ℝ := ‖A.pt - A'.pt‖ + ‖B.pt - B'.pt‖

theorem error_ge : 0 ≤ A.error A' B B' := by
  unfold error
  positivity

theorem start_close (h : ‖A.pt - A'.pt‖ ≤ δ) :
    CloseSites δ A.start A'.start := by
  have hδ := (norm_nonneg _).trans h
  refine ⟨?_, by simpa [start] using hδ, rfl, rfl⟩
  change ‖(e.vec - A.pt) - (e.vec - A'.pt)‖ ≤ δ
  rw [show (e.vec - A.pt) - (e.vec - A'.pt) = A'.pt - A.pt by abel, norm_sub_rev]
  exact h

theorem finish_close (h : ‖A.pt - A'.pt‖ ≤ δ) :
    CloseSites δ A.finish A'.finish := by
  have hδ := (norm_nonneg _).trans h
  refine ⟨by simpa [finish] using hδ, ?_, rfl, rfl⟩
  change ‖(e.vec - A.pt) - (e.vec - A'.pt)‖ ≤ δ
  rw [show (e.vec - A.pt) - (e.vec - A'.pt) = A'.pt - A.pt by abel, norm_sub_rev]
  exact h

theorem segment_close (d : ℕ) (i : ℤ) :
    CloseSites (A.error A' B B') (A.segment B d i) (A'.segment B' d i) := by
  unfold segment
  by_cases hi : i = 0
  · rw [ite_eq_left hi, ite_eq_left hi]
    exact A.start_close A' (le_add_of_nonneg_right (norm_nonneg _))
  · rw [ite_eq_right hi, ite_eq_right hi]
    by_cases hj : i = (d:ℤ)
    · rw [ite_eq_left hj, ite_eq_left hj]
      exact B.finish_close B' (le_add_of_nonneg_left (norm_nonneg _))
    · rw [ite_eq_right hj, ite_eq_right hj]
      exact CloseSites.refl (A.error_ge A' B B') _

variable {d : ℕ}

/-- A complete block can be covered in the maximum metric by covering
its two endpoints, with the same Lipschitz constant for all odd d. -/
theorem block_estimate (hr : |ρ| ≤ (1:ℝ)/1024)
    (hx : Solves (A.segment B d) ρ X) (hy : Solves (A'.segment B' d) ρ Y)
    (i : ℤ) :
    ‖e.impact ρ X i - e.impact ρ Y i‖ ≤ A.error A' B B' / 16 ∧
    ‖dir (leftLink (A.segment B d) ρ X i) -
      dir (leftLink (A'.segment B' d) ρ Y i)‖ ≤ 5 * A.error A' B B' ∧
    ‖dir (rightLink (A.segment B d) ρ X i) -
      dir (rightLink (A'.segment B' d) ρ Y i)‖ ≤ 5 * A.error A' B B' := by
  have h := A.segment_close A' B B' d
  exact ⟨hx.impact_stability hy hr h e i, hx.left_stability hy hr h i,
    hx.right_stability hy hr h i⟩

/-- The middle of a long path converges in both collision coordinates.
For each integer k the same bound holds k sites away from either end. -/
theorem pole_estimate (hr : |ρ| ≤ (1:ℝ)/1024)
    (hx : Solves (A.segment B d) ρ X) (i k : ℕ)
    (h₁ : k < i) (h₂ : i + k < d) :
    ‖e.impact ρ X i - (1 + ρ) • (e.alt i).vec‖ ≤ tail k / 1024 ∧
    ‖dir (rightLink (A.segment B d) ρ X i) - (e.alt i).vec‖ ≤ tail k / 128 := by
  have hp : ‖X i - (e.alt i).vec‖ ≤ tail k := by
    apply hx.localization (e.vertical hr) hr i k
    intro j h₃ h₄
    exact A.core_site B (by omega) (by omega)
  have hq : ‖X ((i:ℤ)+1) - (e.alt ((i:ℤ)+1)).vec‖ ≤ tail k := by
    apply hx.localization (e.vertical hr) hr ((i:ℤ)+1) k
    intro j h₃ h₄
    exact A.core_site B (by omega) (by omega)
  constructor
  · unfold Axis.impact
    rw [add_smul, one_smul, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (1:ℝ)/1024 * tail k := mul_le_mul hr hp (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  · have hs := A.core_site B (d := d) (i := (i:ℤ)) (by omega) (by omega)
    rw [rightLink, hs]
    have h := chord_dir_dist hr (e.alt i).diam_length (hx.bound i) (hx.bound ((i:ℤ)+1))
      hp hq
    rw [e.alt_next, Axis.opp_vec, Axis.pole_chord _ hr] at h
    exact h

end Endpoint

end Billiards.Optics
