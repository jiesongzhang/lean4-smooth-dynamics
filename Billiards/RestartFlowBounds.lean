module

public import Billiards.RestartFlowInstalled

/-!
# Comparison of elapsed time and number of reflections

At unit speed the two horizontal legs together have length at most four.
Every other leg has length between one half and four. Thus the physical
time of one machine step has the same quadratic order as the reflection
count.
-/

@[expose] public section

noncomputable section
namespace Billiards.Flow

open Entropy Optics
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {f : Frame E} {P : ℕ → E} {n : ℕ} {y z : ℝ}

omit [InnerProductSpace ℝ E] in
theorem near_unit {p q : E} (hp : ‖p-q‖ ≤ 1/64) (hq : ‖q‖ = 1) : ‖p‖ ≤ 2 := by
  have a := norm_add_le (p-q) q
  rw [sub_add_cancel, hq] at a
  linarith

namespace Polygon

variable (h : Polygon O f n y z P) (hl : ‖P 0‖ ≤ 2) (hr : ‖P n‖ ≤ 2)
include h hl hr

theorem vertex_bound (i : ℕ) (hi : i ≤ n) : ‖P i‖ ≤ 2 := by
  by_cases a : i = 0
  · rwa [a]
  by_cases b : i = n
  · rwa [b]
  rcases h.cap i (by omega) (by omega) with e | e
  · exact near_unit e f.v_unit
  · rw [← sub_neg_eq_add] at e
    exact near_unit e ((norm_neg f.V).trans f.v_unit)

theorem subtotal_bounds (m : ℕ) (hm : m ≤ n) :
    (m:ℝ)/2 ≤ subtotal P m ∧ subtotal P m ≤ 4*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hi : m < n := hm
    have hend : leg P m ≤ 4 := (norm_sub_le _ _).trans (by
      linarith [h.vertex_bound hl hr (m+1) hm, h.vertex_bound hl hr m hi.le])
    rw [subtotal_succ, Nat.cast_succ]
    constructor <;> linarith [ih hi.le, h.leg_bound m hi]

theorem time_bounds :
    ((n:ℝ)+1)/2 ≤ duration f P n ∧ duration f P n ≤ 4*((n:ℝ)+1) := by
  have b := h.subtotal_bounds hl hr n le_rfl
  constructor
  · unfold duration
    linarith [h.entry_bound, h.exit_bound]
  · have a := (abs_le.mp (abs_real_inner_le_norm (P 0) f.H)).1
    have c := (abs_le.mp (abs_real_inner_le_norm (P n) f.H)).2
    rw [f.h_unit] at a c
    unfold duration entryTime exitTime X
    linarith

end Polygon
end Billiards.Flow

namespace Billiards.Entropy.BeamChain

open Billiards.Flow Billiards.Coding Billiards.Restart Billiards.Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {δ : ℝ} {f : Frame E} {O : Oval E} {Q A : Type} {blank : A} {T : Table Q A}
  (S : BeamChain T δ blank f)

theorem flight_bounds (H : Installed S.sides O) (hδ : δ ≤ 1/64) (R : S.Routing)
    (c : Config Q A) :
    (S.length c:ℝ)/2 ≤ (S.beamReturn H hδ R).time (address c) ∧
      (S.beamReturn H hδ R).time (address c) ≤ 4*(S.length c:ℝ) := by
  let F := S.returnFamily H hδ R
  let i := address c
  have zero : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hy := F.src i 0 zero
  have hz := F.dst i 0 zero
  have e : F.path i 0 =
      positions S.sides (depth S.beams S.M i) _ _ hy hz :=
    beamPath_eq S.sides _ hy hz
  have h₁ : ‖F.path i 0 0‖ ≤ 2 := by
    rw [e, positions_left]
    exact near_unit (S.sides.nearL _ hy) ((norm_neg f.H).trans f.h_unit)
  have h₂ : ‖F.path i 0 (F.n i)‖ ≤ 2 := by
    change ‖F.path i 0 (depth S.beams S.M i + 2)‖ ≤ 2
    rw [e, positions_right]
    exact near_unit (S.sides.nearR _ hz) f.h_unit
  have hlen : S.length c = F.n i + 1 := (S.length_formula c).1
  rw [hlen, Nat.cast_succ]
  exact (F.polygon i 0 zero).time_bounds h₁ h₂

end Billiards.Entropy.BeamChain
