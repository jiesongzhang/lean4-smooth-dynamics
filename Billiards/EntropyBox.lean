module

public import Billiards.EntropyFieldNames
public import Billiards.OpticsField

/-!
# Evaluating locally Lipschitz fields without a global size bound

When the exact arguments lie in the optical box, clipping changes neither
one. Only the Lipschitz estimate on the box is needed to transfer the
dyadic evaluation guarantee to named inputs.
-/

@[expose] public section

noncomputable section
namespace Billiards.Optics.GridField

open Billiards.Effective

theorem estimate_box {G : Pair → Pair → Pair}
    (hc : ∀ x y u v, box x y → box u v →
      ‖G x y - G u v‖ ≤ 20 * (‖x-u‖ + ‖y-v‖))
    {a b : Pair} (inside : box a b) (p q : GridPair) (z : Pair) (n : ℕ)
    (ha : ‖unpack p - a‖ ≤ step (6+n)) (hb : ‖unpack q - b‖ ≤ step (6+n))
    (hz : ‖z - G (unpack (grid centerCode p)) (unpack (grid zeroCode q))‖ ≤ step (6+n)) :
    ‖z - G a b‖ ≤ step n := by
  have h₁ := project_near centers ha
  have h₂ := project_near 0 hb
  have h₀ : ‖b - 0‖ ≤ (1:ℝ)/128 := by rw [sub_zero]; exact inside.2
  rw [project_fixed inside.1, ← unpack_center] at h₁
  rw [project_fixed h₀, ← unpack_zero] at h₂
  have hl := hc _ _ _ _ (grid_box p q) inside
  have hd := (norm_sub_le_norm_sub_add_norm_sub z
    (G (unpack (grid centerCode p)) (unpack (grid zeroCode q))) (G a b)).trans
      (add_le_add hz hl)
  have he : (64:ℝ) * step (6+n) = step n := by
    simpa only [show (2:ℝ)^6 = 64 by norm_num] using lipschitz_budget 6 n
  linarith [step_pos (6+n)]

variable {X : Type} [Primcodable X] {F : X → Pair → Pair → Pair}

/-- The grid algorithm suffices for all named inputs in the closed box. -/
theorem extend_box (h : GridField F)
    (hc : ∀ x a b a' b', box a b → box a' b' →
      ‖F x a b - F x a' b'‖ ≤ 20 * (‖a-a'‖ + ‖b-b'‖))
    {a b : X → Pair} (ha : PairNames a) (hb : PairNames b)
    (hb' : ∀ x, box (a x) (b x)) :
    PairNames (fun x => F x (a x) (b x)) := by
  obtain ⟨P,hp,ep⟩ := h
  obtain ⟨A,hA,eA⟩ := ha.program
  obtain ⟨B,hB,eB⟩ := hb.program
  let m (z : X × ℕ) := 6 + z.2
  let i (z : X × ℕ) := (z.1, m z)
  let d (z : X × ℕ) := ((z.1, grid centerCode (A (i z)), grid zeroCode (B (i z))), m z)
  have hm : Computable m := Primrec.nat_add.to_comp.comp (Computable.const 6) Computable.snd
  have hi : Computable i := Computable.fst.pair hm
  have hd : Computable d :=
    (Computable.fst.pair ((grid_program centerCode (hA.comp hi)).pair
      (grid_program zeroCode (hB.comp hi)))).pair hm
  refine PairNames.of_program (fun z => P (d z)) (hp.comp hd) ?_
  intro x n
  exact estimate_box (hc x) (hb' x) (A (x,6+n)) (B (x,6+n))
    (unpack (P (d (x,n)))) n (eA x (6+n)) (eB x (6+n))
    (ep x _ _ (6+n) (grid_box (A (x,6+n)) (B (x,6+n))))

end Billiards.Optics.GridField
