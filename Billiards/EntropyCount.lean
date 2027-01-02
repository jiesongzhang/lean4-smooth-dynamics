module

public import Billiards.EntropyPieces

/-!
# Cardinality of the finite records

One choice of scale for alternating ends, one for tape tails, and the number
of colors suffice. All three are independent of m, the cube root of the
time horizon. There are only polynomially many choices of integer data.
-/

@[expose] public section

namespace Billiards.Entropy

def Growth (f : ℕ → ℕ) : Prop :=
  ∃ B : ℕ, 1 ≤ B ∧ ∀ m : ℕ, 0 < m → f m ≤ B ^ m

namespace Growth

theorem const (a : ℕ) : Growth (fun _ => a) := by
  refine ⟨a+1, by omega, fun m hm => ?_⟩
  apply (Nat.le_succ a).trans
  simpa using (pow_le_pow_right₀ (show 1 ≤ a+1 by omega) (show 1 ≤ m from hm))

theorem mul {f g : ℕ → ℕ} (hf : Growth f) (hg : Growth g) :
    Growth (fun m => f m * g m) := by
  obtain ⟨B, hB, hb⟩ := hf
  obtain ⟨C, hC, hc⟩ := hg
  refine ⟨B * C, Nat.mul_pos hB hC, fun m hm => ?_⟩
  rw [mul_pow]
  exact Nat.mul_le_mul (hb m hm) (hc m hm)

theorem cube : Growth (fun m => m ^ 3 + 1) := by
  refine ⟨2 ^ 3, by decide, fun m _ => ?_⟩
  have h : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  calc
    _ ≤ (m + 1) ^ 3 := by nlinarith
    _ ≤ (2 ^ m) ^ 3 := Nat.pow_le_pow_left h 3
    _ = _ := by rw [← pow_mul, Nat.mul_comm m, pow_mul]

theorem head : Growth (fun m => 2 * m ^ 3 + 1) := by
  obtain ⟨B, hB, h⟩ := (const 2).mul cube
  refine ⟨B, hB, fun m hm => ?_⟩
  exact le_trans (by omega : 2 * m ^ 3 + 1 ≤ 2 * (m ^ 3 + 1)) (h m hm)

theorem window (a : ℕ) : Growth (fun m => a ^ (2 * (4 * m) + 1)) := by
  obtain ⟨B, hB, h⟩ := const a
  refine ⟨(a ^ 8 + 1) * B, Nat.mul_pos (by omega) hB, fun m hm => ?_⟩
  change a ^ (2 * (4 * m) + 1) ≤ ((a ^ 8 + 1) * B) ^ m
  rw [show 2 * (4 * m) = 8 * m by ring, pow_succ a (8*m), pow_mul a 8 m, mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ _) m) (h m hm)

theorem piece (P r : ℕ) :
    Growth (fun m => Fintype.card (PieceRecord (m ^ 3) P r)) := by
  simp only [PieceRecord, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  exact cube.mul (const _)

theorem blocks (Q A : Type) [Fintype Q] [Fintype A] (L : ℕ) :
    Growth (fun m => Fintype.card (BlockRecord Q A m L)) := by
  simp only [BlockRecord, Window, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  exact cube.mul ((const _).mul (head.mul ((const _).mul (window _))))

end Growth

/-- The two fragments are allowed to be empty, and the central block count
is allowed to vanish. -/
abbrev FullRecord (Q A : Type) (m L P r : ℕ) :=
  PieceRecord (m^3) P r × BlockRecord Q A m L × PieceRecord (m^3) P r

theorem record_growth (Q A : Type) [Fintype Q] [Fintype A] (L P r : ℕ) :
    Growth (fun m => Fintype.card (FullRecord Q A m L P r)) := by
  have pieces := Growth.piece P r
  have blocks := Growth.blocks Q A L
  simpa only [FullRecord, Fintype.card_prod] using pieces.mul (blocks.mul pieces)

end Billiards.Entropy
