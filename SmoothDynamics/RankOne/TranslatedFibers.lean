/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Stabilizer

/-!
# Transporting fibers by a right translation

An ideal gives an equivalence relation preserved by all translations.
Consequently a point over the translated base value is a translate by the
same group element of a point of the original fiber. This is the algebraic
part of the extension of transverse coordinates in §3.6.
-/

@[expose] public section

open Function

namespace SmoothDynamics.RankOne.RightTranslations

variable {G X Y : Type*} [Group G] {R : RightTranslations G X} {q : X → Y}

/-- The right action maps fibers into fibers. -/
def PreservesFibers (R : RightTranslations G X) (q : X → Y) : Prop :=
  ∀ ⦃x y : X⦄, q x = q y → ∀ g, q (R.act g x) = q (R.act g y)

/-- Translate a whole fiber, including the converse inclusion. -/
theorem PreservesFibers.over_translate (h : R.PreservesFibers q) {x z : X} {c : G} :
    q z = q (R.act c x) ↔ ∃ y, q y = q x ∧ R.act c y = z := by
  constructor
  · intro hz
    refine ⟨R.act c⁻¹ z, ?_, by rw [← R.mul, inv_mul_cancel, R.one]⟩
    simpa only [← R.mul, mul_inv_cancel, R.one] using h hz c⁻¹
  · rintro ⟨y, hy, rfl⟩
    exact h hy c

/-- The normal-subgroup version of transport does not require exponential
coordinates. -/
theorem preservesFibers_of_normal {N : Subgroup G} [N.Normal]
    (h : ∀ x y, q x = q y ↔ ∃ n ∈ N, R.act n x = y) : R.PreservesFibers q := by
  intro x y hxy g
  obtain ⟨n, hn, rfl⟩ := (h x y).mp hxy
  refine (h _ _).mpr ⟨g⁻¹ * n * g, ?_, ?_⟩
  · simpa only [inv_inv] using Subgroup.Normal.conj_mem n hn g⁻¹
  · rw [← R.mul, ← R.mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {expG : L → G} {J : LieIdeal ℝ L}

/-- The same transport for the concrete projection by an ideal. -/
theorem ExponentialLaws.preservesFibers (D : ExponentialLaws expG) (P : ProductCongruence expG)
    (hs : Surjective expG) (h : ∀ x y, R.SameCoset expG J x y ↔ q x = q y) :
    R.PreservesFibers q := by
  intro x y hxy g
  obtain ⟨v, rfl⟩ := hs g
  exact (h _ _).mp (D.translate_coset P ((h _ _).mpr hxy) v)

/-- The two short translations along the nonzero-sign plaques disappear
after projection, even when followed by a neutral translation. -/
theorem ExponentialLaws.extended_coordinate (D : ExponentialLaws expG)
    (P : ProductCongruence expG) (h : ∀ x y, R.SameCoset expG J x y ↔ q x = q y)
    {x y : X} (hxy : R.SameCoset expG J x y) {s v : L} (hs : s ∈ J) (hv : v ∈ J)
    (c : L) : q (R.act (expG s * expG v * expG c) y) = q (R.act (expG c) x) := by
  have H := D.coset_equivalence P R J
  have h' : R.SameCoset expG J x (R.act (expG v) (R.act (expG s) y)) :=
    H.trans (H.trans hxy ⟨s, hs, rfl⟩) ⟨v, hv, rfl⟩
  rw [R.mul, R.mul]
  exact ((h _ _).mp (D.translate_coset P h' c)).symm

end SmoothDynamics.RankOne.RightTranslations
