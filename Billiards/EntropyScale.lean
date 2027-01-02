module

public import Billiards.EntropyHeight
public import Billiards.Branches

/-! # The exact scale of each matched pair of beams

The minimum of the two geometric widths recovers the integer scale used
to set the collision count. This argument includes the factor for the
old head's word length even on the target side.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Restart Billiards.Coding

def beamScale (I J : Beam) : ℕ :=
  ⌈Real.logb 2 (min I.width J.width)⁻¹⌉₊

def reflections (M : ℕ) (I J : Beam) : ℕ :=
  2 * (M + beamScale I J ^ 2) + 2

theorem scale_head (a b : ℕ) (k j : ℤ) : k.natAbs + 1 ≤ scale a b k j := by
  have := abs_le_idx k
  unfold scale
  omega

theorem scale_upper (a b : ℕ) {k j : ℤ} (h : |j - k| ≤ 1) :
    scale a b k j ≤ (a + 2*b + 8) * (k.natAbs + 1) := by
  have hi := idx_le k
  have hj := (idx_next h).1
  have h₁ : max (idx k) (idx j) + 1 ≤ 4 * (k.natAbs + 1) := by omega
  have h₂ := Nat.mul_le_mul_left b (show idx k + 1 ≤ 2 * (k.natAbs + 1) by omega)
  unfold scale
  nlinarith

def costFactor (a b M : ℕ) := 2 * (M + (a + 2*b + 8) ^ 2) + 2

theorem clock_upper (a b M : ℕ) {k j : ℤ} (h : |j - k| ≤ 1) :
    clock a b M k j ≤ costFactor a b M * weight k := by
  have h₁ := Nat.pow_le_pow_left (scale_upper a b h) 2
  rw [mul_pow] at h₁
  have h₂ : 1 ≤ weight k := weight_pos k
  have h₃ := Nat.mul_le_mul_left M h₂
  unfold weight at h₂ h₃
  unfold clock costFactor weight
  nlinarith

variable {Q A : Type} (D : Alphabet A) (label : Q ↪ ℕ) {ρ : ℝ} (hρ : 0 < ρ)
  (blank : A) (T : Table Q A) {a b : ℕ}

theorem beam_width (hr : ρ = ((2 : ℝ)^a)⁻¹) (hb : D.base = 2 ^ b)
    (c : Config Q A) (n : ℕ) :
    (beam D label ρ hρ c n).width =
      ((2 : ℝ) ^ (a + b*n + 2*(idx c.head + 1)))⁻¹ := by
  change ρ * (1 / 4 : ℝ) ^ (idx c.head + 1) * ((D.base : ℝ) ^ n)⁻¹ = _
  have hbase : (D.base : ℝ) = 2 ^ b := by exact_mod_cast hb
  rw [hr, hbase, show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num]
  simp only [pow_add, pow_mul, inv_pow, mul_inv_rev]
  ring

theorem shorter_width (hr : ρ = ((2 : ℝ)^a)⁻¹) (hb : D.base = 2 ^ b)
    (c : Config Q A) :
    min (source D label ρ hρ blank (address c)).width
        (target D label ρ hρ blank T (address c)).width =
      ((2 : ℝ) ^ scale a b c.head (T.step c).head)⁻¹ := by
  rw [source_eq, target_eq, beam_width D label hρ hr hb, beam_width D label hρ hr hb, scale]
  rcases le_total (idx c.head) (idx (T.step c).head) with h | h
  · rw [max_eq_right h]
    apply min_eq_right
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  · rw [max_eq_left h]
    apply min_eq_left
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))

theorem matched_scale (hr : ρ = ((2 : ℝ)^a)⁻¹) (hb : D.base = 2 ^ b)
    (c : Config Q A) :
    beamScale (source D label ρ hρ blank (address c))
      (target D label ρ hρ blank T (address c)) =
    scale a b c.head (T.step c).head := by
  rw [beamScale, shorter_width D label hρ blank T hr hb, inv_inv, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, Nat.ceil_natCast]

theorem matched_reflections (hr : ρ = ((2 : ℝ)^a)⁻¹) (hb : D.base = 2 ^ b)
    (M : ℕ) (c : Config Q A) :
    reflections M (source D label ρ hρ blank (address c))
      (target D label ρ hρ blank T (address c)) =
    clock a b M c.head (T.step c).head := by
  rw [reflections, matched_scale D label hρ blank T hr hb, clock]

theorem collision_estimate (hr : ρ = ((2 : ℝ)^a)⁻¹) (hb : D.base = 2 ^ b)
    (M : ℕ) (c : Config Q A) :
    let n := reflections M (source D label ρ hρ blank (address c))
      (target D label ρ hρ blank T (address c))
    weight c.head ≤ n ∧ n ≤ costFactor a b M * weight c.head := by
  dsimp only
  rw [matched_reflections D label hρ blank T hr hb]
  exact ⟨clock_lower _ _ _ _ _, clock_upper a b M (T.move_bound c)⟩

/-- A finite search space for all branch pairs up to a given scale. -/
abbrev addressRange (Q A : Type) (n : ℕ) :=
  Σ k : ↥(Finset.Icc (-(n:ℤ)) (n:ℤ)), Q × (Fin (idx k.val + 1) → A)

def forgetBound (n : ℕ) : addressRange Q A n → Address Q A :=
  fun x => ⟨x.1.val, x.2⟩

theorem scale_range (hr : ρ = ((2 : ℝ)^a)⁻¹) (hb : D.base = 2 ^ b)
    (n : ℕ) {i : Address Q A}
    (h : beamScale (source D label ρ hρ blank i) (target D label ρ hρ blank T i) ≤ n) :
    i ∈ Set.range (forgetBound (Q := Q) (A := A) n) := by
  have h₁ := matched_scale D label hρ blank T hr hb (reprAt blank i)
  rw [address_reprAt] at h₁
  have h₂ : i.1.natAbs + 1 ≤ n := (scale_head a b _ _).trans (h₁.ge.trans h)
  have mem : i.1 ∈ Finset.Icc (-(n:ℤ)) (n:ℤ) := Finset.mem_Icc.mpr (by omega)
  exact ⟨⟨⟨i.1, mem⟩, i.2⟩, rfl⟩

theorem finite_scales [Finite Q] [Finite A]
    (hr : ρ = ((2 : ℝ)^a)⁻¹) (hb : D.base = 2 ^ b) (n : ℕ) :
    {i | beamScale (source D label ρ hρ blank i) (target D label ρ hρ blank T i) ≤ n}.Finite := by
  exact (Set.finite_range (forgetBound (Q := Q) (A := A) n)).subset
    (fun _ hi => scale_range D label hρ blank T hr hb n hi)

end Billiards.Entropy
