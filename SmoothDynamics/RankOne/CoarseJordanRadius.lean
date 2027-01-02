/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseOrderingData

/-!
# Contraction tested on ordinary common eigenrows

The primary estimate applies also to the single block given by the
identity. This yields a spectral test with no restrictions on the
phases or Jordan blocks, including the zero-dimensional case.
-/

@[expose] public section

open Multiplicative

namespace SmoothDynamics.RankOne.Coarse

variable {k N : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z)}
    {L : LinearFlag Z N} {W : Fin N → Set ((Fin k → ℝ) →L[ℝ] ℝ)}

/-- Strict negativity on one block produces a strict spectral gap
there, independently of the other blocks. -/
theorem WeightBound.radius_lt_one (h : WeightBound L A W) (b : Fin k → ℤ)
    (i : Fin N) (hp : L.Preserved (A (ofAdd b)))
    (hn : ∀ φ ∈ W i, φ (latticePoint b) < 0) :
    gelfandRadius ((A (ofAdd b)).toContinuousLinearMap.comp (L.P i.val)) < 1 := by
  obtain ⟨c, hc, he⟩ := negative_ray_bound (W i) (h.finite i) (latticePoint b) hn
  obtain ⟨C, d, _, hC⟩ := h.along (v := latticePoint b)
    (m := fun n ↦ n • b) (r := 0) le_rfl (by
      intro n
      rw [latticePoint_nsmul, sub_self, norm_zero])
  refine LinearFlag.spectral_on_slope (i := i) (C := C) (d := d)
    hp (Real.exp_pos c).le (Real.exp_lt_one_iff.mpr hc) fun n _ ↦ ?_
  have hb := hC i c he n
  rw [ofAdd_nsmul, map_pow] at hb
  exact hb

/-- An element of a real lattice representation contracts precisely
when every joint complex row character contracts. -/
theorem radius_lt_one_iff_rows [FiniteDimensional ℝ Z]
    (A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z)) (b : Fin k → ℤ) :
    gelfandRadius (A (ofAdd b)).toContinuousLinearMap < 1 ↔
      ∀ χ ∈ charactersIn (rowAction A) ⊤, characterWeight χ (latticePoint b) < 0 := by
  refine ⟨fun hb ↦ rowCharacter_negative hb, fun h ↦ ?_⟩
  rcases subsingleton_or_nontrivial Z with hZ | hZ
  · have hz : (A (ofAdd b)).toContinuousLinearMap = 0 :=
      ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
    exact (gelfandRadius_le_norm _).trans_lt (by rw [hz, norm_zero]; exact zero_lt_one)
  let L : LinearFlag Z 1 :=
    { P := fun _ ↦ 1
      cross := by
        intro i j hi hj hij
        exact (hij ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)).trans
          (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)).symm)).elim
      total := fun z ↦ by simp }
  have hn (i : Fin 1) : L.P i.val ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : Z)
    exact fun he ↦ hx (congrArg (fun T : Z →L[ℝ] Z ↦ T x) he)
  have hp (m) : L.Preserved (A (ofAdd m)) := fun _ _ _ ↦ rfl
  have hw := WeightBound.of_preserved hp hn
  have he : (A (ofAdd b)).toContinuousLinearMap.comp (L.P (0 : Fin 1).val) =
      (A (ofAdd b)).toContinuousLinearMap := ContinuousLinearMap.ext fun _ ↦ rfl
  rw [← he]
  apply hw.radius_lt_one b 0 (hp b)
  rintro _ ⟨χ, ⟨u, _, hu, hχ⟩, rfl⟩
  exact h χ ⟨u, Submodule.mem_top, hu, hχ⟩

end SmoothDynamics.RankOne.Coarse
