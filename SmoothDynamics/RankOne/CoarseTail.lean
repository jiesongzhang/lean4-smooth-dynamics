/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseLinear
public import SmoothDynamics.RankOne.CoarseSpectral
public import SmoothDynamics.RankOne.Radius

/-!
# The parent model space and its transported parametrization

The model parameter space of a parent is the intersection of the
previous kernels. A marking need only be a homeomorphism to identify
its local image with the corresponding nonlinear fiber.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {N : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace LinearFlag

variable (L : LinearFlag Z N) (i : Fin N)

/-- The linear model of the remaining plaque. -/
def remaining : Submodule ℝ Z where
  carrier := {z | ∀ j, j < i.val → L.P j z = 0}
  zero_mem' := fun j _ ↦ map_zero _
  add_mem' := by
    intro a b ha hb j hj
    rw [map_add, ha j hj, hb j hj, zero_add]
  smul_mem' := by
    intro c a ha j hj
    rw [map_smul, ha j hj, smul_zero]

/-- Keep the endpoint slope inside the current parent. -/
def keep (z : L.remaining i) : L.remaining i :=
  ⟨L.P i.val z.val, fun j hj ↦ L.cross j i.val (hj.trans i.isLt) i.isLt hj.ne _⟩

theorem keep_continuous : Continuous (L.keep i) :=
  ((L.P i.val).continuous.comp continuous_subtype_val).subtype_mk _

theorem keep_zero : L.keep i 0 = 0 := Subtype.ext (map_zero _)

theorem preserved_subspace {A : Z ≃L[ℝ] Z} (h : L.Preserved A) (z : L.remaining i) :
    A z.val ∈ L.remaining i := by
  intro j hj
  rw [← h j (hj.trans i.isLt), z.property j hj, map_zero]

/-- Model dynamics restricted to a parent as a permutation. -/
def restrict (A : Z ≃L[ℝ] Z) (h : L.Preserved A) : Equiv.Perm (L.remaining i) where
  toFun z := ⟨A z.val, L.preserved_subspace i h z⟩
  invFun z := ⟨A.symm z.val, L.preserved_subspace i h.inverse z⟩
  left_inv z := Subtype.ext (A.symm_apply_apply z.val)
  right_inv z := Subtype.ext (A.apply_symm_apply z.val)

theorem restrict_zero (A : Z ≃L[ℝ] Z) (h : L.Preserved A) : L.restrict i A h 0 = 0 :=
  Subtype.ext (map_zero _)

theorem restrict_keep (A : Z ≃L[ℝ] Z) (h : L.Preserved A) (z : L.remaining i) :
    L.restrict i A h (L.keep i z) = L.keep i (L.restrict i A h z) :=
  Subtype.ext (h i.val i.isLt z.val)

theorem restrict_iterate (A : Z ≃L[ℝ] Z) (h : L.Preserved A) (n : ℕ) (z : L.remaining i) :
    ((L.restrict i A h)^[n] z).val = A^[n] z.val :=
  (show Semiconj Subtype.val (L.restrict i A h) A from fun _ ↦ rfl).iterate_right n z

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] (H : Marking X Z E) (x : X)

/-- The same homeomorphism is restricted on the source only. -/
def param (z : L.remaining i) : E := H.chart x z.val

theorem param_zero : L.param i H x 0 = 0 := H.zero x

theorem param_cont : Continuous (L.param i H x) :=
  (H.chart x).continuous.comp continuous_subtype_val

theorem parametrizes : Parametrizes (L.selectors H) i.val x (L.param i H x) (L.keep i) := by
  constructor
  · intro s hs
    have hu : s ∈ comap (fun z : L.remaining i ↦ z.val) (𝓝 (0 : Z)) := by
      change s ∈ comap Subtype.val (𝓝 ((0 : L.remaining i).val))
      rw [← nhds_subtype_eq_comap]
      exact hs
    obtain ⟨t, ht, hsub⟩ := mem_comap.mp hu
    have hlim : Tendsto (H.chart x).symm (𝓝 0) (𝓝 0) := by
      simpa only [H.symm_zero] using (H.chart x).symm.continuous.tendsto 0
    filter_upwards [hlim ht] with w hw
    intro h
    have hm : (H.chart x).symm w ∈ L.remaining i := by
      intro j hj
      apply (H.chart x).injective
      rw [H.zero]
      exact h j hj
    exact ⟨⟨_, hm⟩, hsub hw, (H.chart x).apply_symm_apply w⟩
  · exact Eventually.of_forall fun z ↦ L.apply_chart H _ _ _

theorem param_conjugates (A : Z ≃L[ℝ] Z) (h : L.Preserved A) :
    Semiconj (L.param i H x) (L.restrict i A h) (H.change id A x) :=
  fun z ↦ (H.change_apply id A x z.val).symm

end LinearFlag


end SmoothDynamics.RankOne.Coarse
