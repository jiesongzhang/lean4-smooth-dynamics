module

public import Mathlib

/-!
# Coarse timing for suspension flows

One finite-valued observation of the accumulated return time per q
successive returns suffices. The number of colors is independent of q,
because two possible arrival times are already close at the preceding
observation and the roof errors add up to less than one color width.
-/

@[expose] public section

namespace Billiards.Entropy.Timing

/-- The residue of a time bin. -/
noncomputable def tick (N : ℕ) (δ x : ℝ) : Fin (N+1) :=
  ⟨⌊x / δ⌋₊ % (N+1), Nat.mod_lt _ (Nat.succ_pos N)⟩

theorem tick_close {δ x y : ℝ} {N : ℕ} (hd : 0 < δ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (coarse : |x - y| ≤ N * δ) (same : tick N δ x = tick N δ y) :
    |x - y| < δ := by
  have h : Nat.ModEq (N+1) ⌊x / δ⌋₊ ⌊y / δ⌋₊ := congrArg Fin.val same
  have a := Nat.floor_le (div_nonneg hx hd.le)
  have b := Nat.floor_le (div_nonneg hy hd.le)
  have a' := Nat.lt_floor_add_one (x / δ)
  have b' := Nat.lt_floor_add_one (y / δ)
  have c : |x / δ - y / δ| ≤ (N : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact coarse
  have gap : |(⌊y / δ⌋₊ : ℝ) - (⌊x / δ⌋₊ : ℝ)| < (N : ℝ) + 1 := by
    obtain ⟨hl, hr⟩ := abs_le.mp c
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have eq := h.eq_of_abs_lt (by exact_mod_cast gap)
  rw [eq] at a a'
  have fine : |x / δ - y / δ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rwa [← sub_div, abs_div, abs_of_pos hd, div_lt_iff₀ hd, one_mul] at fine

theorem drift {x y : ℕ → ℝ} {M : ℕ} {d : ℝ}
    (step : ∀ i < M, |(x (i+1) - x i) - (y (i+1) - y i)| ≤ d)
    (i j : ℕ) (hj : i + j ≤ M) :
    |x (i+j) - y (i+j)| ≤ |x i - y i| + j * d := by
  induction j with
  | zero => simp
  | succ j ih =>
    have a := ih (by omega)
    have b := step (i+j) (by omega)
    rw [Nat.add_succ, Nat.cast_succ]
    obtain ⟨al, ar⟩ := abs_le.mp a
    obtain ⟨bl, br⟩ := abs_le.mp b
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Between two checkpoints the accumulated error is less than twice
the chosen tolerance, even after an arbitrary number of checkpoints. -/
theorem track {x y : ℕ → ℝ} {q k N : ℕ} {δ : ℝ}
    (hd : 0 < δ) (hq : 0 < q) (hN : 2 * δ ≤ N * δ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (start : |x 0 - y 0| ≤ N * δ)
    (step : ∀ i < q * k, |(x (i+1) - x i) - (y (i+1) - y i)| ≤ δ / q)
    (same : ∀ a < k, tick N δ (x (q * a)) = tick N δ (y (q * a))) :
    ∀ i < q * k, |x i - y i| < 2 * δ := by
  have qpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have span : (q : ℝ) * (δ / q) = δ := by field_simp
  have checkpoints : ∀ a < k, |x (q*a) - y (q*a)| < δ := by
    intro a ha
    apply tick_close hd (hx _) (hy _) _ (same a ha)
    induction a with
    | zero => simpa using start
    | succ a ih =>
      have prev := tick_close hd (hx _) (hy _) (ih (by omega)) (same a (by omega))
      have bound := Nat.mul_le_mul_left q ha.le
      rw [Nat.mul_succ] at bound ⊢
      have diff := drift step (q*a) q bound
      rw [span] at diff
      linarith
  intro i hi
  have hj : i / q < k := (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [Nat.mul_comm] using hi)
  have hmod : (↑(i%q) : ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt i hq).le
  have split : q * (i / q) + i % q = i := Nat.div_add_mod i q
  have diff := drift step (q * (i / q)) (i % q) (by omega)
  rw [split] at diff
  have error := mul_le_mul_of_nonneg_right hmod (div_nonneg hd.le qpos.le)
  rw [span] at error
  linarith [checkpoints (i/q) hj]

end Billiards.Entropy.Timing
