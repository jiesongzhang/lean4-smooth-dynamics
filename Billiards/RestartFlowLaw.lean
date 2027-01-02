module

public import Billiards.RestartFlowMotion

/-!
# Physical properties of flight histories

Finite histories preserve speed and concatenate. At a boundary start
with unit speed, each positive flight agrees with the collision map
defined by the next boundary hit on the ray.
-/

@[expose] public section

noncomputable section
namespace Billiards.Flow

open Entropy Optics
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {p q r : E × E} {s t : ℝ}

theorem bounce_norm (v n : E) (hn : ‖n‖ = 1) : ‖bounce v n‖ = ‖v‖ := by
  have h : ‖bounce v n‖ ^ 2 = ‖v‖ ^ 2 := by
    have e : ⟪n,v⟫_ℝ = ⟪v,n⟫_ℝ := real_inner_comm _ _
    rw [← real_inner_self_eq_norm_sq, bounce]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, e, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_eq_abs, hn, mul_one, sq_abs]
    ring
  nlinarith [norm_nonneg (bounce v n), norm_nonneg v]

theorem Impact.speed (a : Impact O p s q) : ‖q.2‖ = ‖p.2‖ := by
  rw [← a.reflect]
  exact bounce_norm _ _ (O.unit _ a.boundary)

theorem At.speed (h : At O p s q) : ‖q.2‖ = ‖p.2‖ := by
  induction h with
  | free => rfl
  | hit a _ ih => exact ih.trans a.speed

theorem Impact.collision (a : Impact O p s q)
    (h : p.1 ∈ frontier O.body) (hv : ‖p.2‖ = 1) : O.collision p = q := by
  have he : q.1 - p.1 = s • p.2 := by
    rw [← a.endpoint]
    simp [advance]
  have hn : ‖q.1 - p.1‖ = s := by
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos a.pos, hv, mul_one]
  have ne : q.1 ≠ p.1 := sub_ne_zero.mp (norm_pos_iff.mp (hn.symm ▸ a.pos))
  have hd : dir (q.1 - p.1) = p.2 := by
    rw [dir, hn, he, smul_smul, inv_mul_cancel₀ a.pos.ne', one_smul]
  have hc := O.collision_chord h a.boundary ne
  rw [hd, a.reflect] at hc
  exact hc

theorem At.body (h : At O p s q) (hp : p.1 ∈ O.body) : q.1 ∈ O.body := by
  induction h with
  | @free p t a =>
    rcases a.nonneg.eq_or_lt with e | e
    · rwa [← e, advance_zero]
    · exact interior_subset (a.inside _ e le_rfl)
  | hit a _ ih => exact ih (O.boundary_inside a.boundary)

theorem At.continue_iff (h : At O p s q) (ht : 0 ≤ t) (z : E × E) :
    At O p (s+t) z ↔ At O q t z := by
  induction h with
  | free a => exact ⟨a.after ht, a.prepend⟩
  | hit a b ih =>
    rw [add_assoc]
    exact (Iff.intro (a.after (add_nonneg b.nonneg ht)) (At.hit a)).trans ih

theorem At.shift (h : At O p s q) (ht : 0 ≤ t) :
    motion O (s+t) p = motion O t q :=
  congrArg select (funext fun z => propext (h.continue_iff ht z))

theorem At.prefix (h : At O p s q) (ht : 0 ≤ t) (hle : t ≤ s) :
    At O p t (motion O t p) := by
  suffices ∃ r, At O p t r by
    obtain ⟨r, hr⟩ := this
    rwa [hr.value]
  induction h generalizing t with
  | free a => exact ⟨_, .free ⟨ht, fun u hu hv => a.inside u hu (hv.trans hle)⟩⟩
  | @hit p q r u v a b ih =>
    rcases lt_or_ge t u with e | e
    · exact ⟨_, .free (a.clear ht e)⟩
    · obtain ⟨z, hz⟩ := ih (sub_nonneg.mpr e) (by linarith)
      have hh := At.hit a hz
      rw [show u + (t-u) = t by ring] at hh
      exact ⟨z, hh⟩

end Billiards.Flow
