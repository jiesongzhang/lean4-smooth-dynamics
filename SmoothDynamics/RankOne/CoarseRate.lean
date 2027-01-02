/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseMarked

/-!
# Signed model bounds from a common full marking

The linear operator used on a slope is the full model map composed
with the corresponding projection. This realizes the restriction on
the full logarithm space, acting by zero on all other summands.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X Z E W : Type*} [MetricSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : ℕ} {p : X → E → X} {e : X → W} {g : Equiv.Perm X} {T : Z ≃L[ℝ] Z}

omit [NormedSpace ℝ E] in
theorem Acts.inverse {H : Marking X Z E} (h : Acts H p g T) :
    Acts H p g.symm T.symm := by
  intro x z
  apply g.injective
  rw [h, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

namespace Marked

variable (M : Marked e p Z N)

/-- Hölder continuity of the observed marked orbit in bounded
logarithmic coordinates. -/
def Observed : Prop :=
  BoundedHolder (fun x ↦ e ∘ p x ∘ M.H.chart x) M.H.θ

theorem carries (ha : Acts M.H p g T) (ht : M.L.Preserved T)
    (hd : ∀ x, DifferentiableAt ℝ (M.H.change g T x) 0) :
    Carries M.R N p g := by
  intro x
  refine ⟨M.H.change g T x, M.H.change_zero _ _ _, hd x, ?_⟩
  filter_upwards [M.L.transports M.H ht g] with w hw
  constructor
  · obtain ⟨z, rfl⟩ := (M.H.chart x).surjective w
    rw [M.H.change_apply, ha]
  · intro i hi h
    exact (hw x i hi).symm.trans (congrArg (M.H.change g T x) h)

theorem rate (ho : M.Observed) (ha : Acts M.H p g T) (ht : M.L.Preserved T)
    {i : ℕ} (hi : i < N) (hr : gelfandRadius (T.toContinuousLinearMap.comp (M.L.P i)) < 1) :
    ModelRate g e p M.R i (T.toContinuousLinearMap.comp (M.L.P i)) := by
  let act := fun x z ↦ p x (M.H.chart x (M.L.P i z))
  refine ⟨hr, ⟨act, fun x ↦ (M.H.chart x).symm, M.H.θ, M.H.pos, M.H.small,
    M.H.symm_zero, ?_, ?_, ?_, ?_⟩⟩
  · exact fun _ _ _ ↦ rfl
  · intro x z
    change g (p x (M.H.chart x (M.L.P i z))) =
      p (g x) (M.H.chart (g x) (M.L.P i (T (M.L.P i z))))
    rw [ha, ← ht i hi, M.L.fixed hi]
  · obtain ⟨L, hl, hL⟩ := M.H.inverse 1 one_pos
    refine ⟨L, hl, fun x u hu w hw ↦ ?_⟩
    rw [mem_ball, dist_zero_right] at hu hw
    exact hL x u hu.le w hw.le
  · intro r h
    obtain ⟨L, hl, hL⟩ := BoundedHolder.precomp ho M.H.pos.le (M.L.P i) r h
    exact ⟨L, hl.le, hL⟩

end Marked

/-- The action tested by the chamber criterion, expressed in the same
marking and full charts as the original contracting element. -/
structure TestAction (M : Marked e p Z N) (g : Equiv.Perm X) where
  T : Z ≃L[ℝ] Z
  commutes : Function.Commute M.F g
  action : Acts M.H p g T
  preserves : M.L.Preserved T
  diff : ∀ x, DifferentiableAt ℝ (M.H.change g T x) 0

namespace TestAction

variable {M : Marked e p Z N} (G : TestAction M g)

/-- The operator on a slope in the time direction chosen by its sign. -/
noncomputable def signed (i : ℕ) (χ : ℝ) : Z →L[ℝ] Z :=
  (if χ < 0 then G.T else G.T.symm).toContinuousLinearMap.comp (M.L.P i)

theorem negative (ho : M.Observed) {i : ℕ} (hi : i < N) {χ : ℝ}
    (hr : gelfandRadius (G.signed i χ) < 1) (h : χ < 0) :
    ModelRate g e p M.R i (G.signed i χ) := by
  rw [signed, ite_eq_left h] at hr ⊢
  exact M.rate ho G.action G.preserves hi hr

theorem positive (ho : M.Observed) {i : ℕ} (hi : i < N) {χ : ℝ}
    (hr : gelfandRadius (G.signed i χ) < 1) (h : 0 < χ) :
    ModelRate g.symm e p M.R i (G.signed i χ) := by
  rw [signed, ite_eq_right (not_lt.mpr h.le)] at hr ⊢
  exact M.rate ho G.action.inverse G.preserves.inverse hi hr

end TestAction


end SmoothDynamics.RankOne.Coarse
