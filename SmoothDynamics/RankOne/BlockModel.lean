/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.ProductConjugacy
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# From a derivative estimate to the split equation

For a stable block `A` and an expanding block `B`, the linear part
of the mixed equation is `(A vₛ, B⁻¹ wᵤ)`. The nonlinear error is
controlled by the derivative of the ordinary coordinate expression.
-/

@[expose] public section

open Metric Set Function Filter Topology

namespace SmoothDynamics.RankOne

variable {S V : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An adapted splitting for the distinguished element. -/
structure BlockModel (S V : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  stable : S →L[ℝ] S
  unstable : V ≃L[ℝ] V
  forward : ‖stable‖ < 1
  backward : ‖unstable.symm.toContinuousLinearMap‖ < 1

namespace BlockModel

variable (A : BlockModel S V)

noncomputable def linear : S × V →L[ℝ] S × V :=
  A.stable.prodMap A.unstable.toContinuousLinearMap

noncomputable def rate := max ‖A.stable‖ ‖A.unstable.symm.toContinuousLinearMap‖

theorem rate_nonneg : 0 ≤ A.rate := le_max_of_le_left (norm_nonneg _)

theorem rate_lt_one : A.rate < 1 := max_lt A.forward A.backward

/-- Correct a stable displacement and an unstable displacement on
opposite sides of the conjugacy equation. -/
noncomputable def correction (u : S × V) : S × V := (u.1, -A.unstable.symm u.2)

noncomputable def mixed (Q : S × V → S × V) (z : (S × V) × (S × V)) : S × V :=
  (A.stable z.1.1, A.unstable.symm z.2.2) + A.correction (Q z.1 - A.linear z.1)

theorem equation (Q : S × V → S × V) (z : (S × V) × (S × V)) :
    Q z.1 = z.2 ↔ A.mixed Q z = (z.2.1, z.1.2) := by
  have h₁ : (A.mixed Q z).1 = (Q z.1).1 := by
    change A.stable z.1.1 + ((Q z.1).1 - A.stable z.1.1) = _
    abel
  have h₂ : A.unstable (A.mixed Q z).2 =
      z.2.2 - ((Q z.1).2 - A.unstable z.1.2) := by
    change A.unstable (A.unstable.symm z.2.2 + -A.unstable.symm
      ((Q z.1).2 - A.unstable z.1.2)) = _
    rw [map_add, map_neg, A.unstable.apply_symm_apply, A.unstable.apply_symm_apply]
    exact (sub_eq_add_neg _ _).symm
  have h : (A.mixed Q z).2 = z.1.2 ↔ (Q z.1).2 = z.2.2 := by
    rw [← A.unstable.injective.eq_iff, h₂, sub_eq_iff_eq_add, add_sub_cancel, eq_comm]
  rw [Prod.ext_iff, Prod.ext_iff (x := A.mixed Q z), h₁, h]

private theorem correct_dist (u v : S × V) :
    dist (A.correction u) (A.correction v) ≤ dist u v := by
  rw [Prod.dist_eq, Prod.dist_eq]
  apply max_le_max le_rfl
  change dist (-A.unstable.symm u.2) (-A.unstable.symm v.2) ≤ _
  rw [dist_neg_neg, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact (A.unstable.symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) A.backward.le)

theorem origin (Q : S × V → S × V) : ‖A.mixed Q 0‖ ≤ ‖Q 0‖ := by
  have h := A.correct_dist (Q 0) 0
  have hz : A.correction 0 = 0 := by simp [correction]
  rw [hz, dist_zero_right, dist_zero_right] at h
  simpa [mixed, Prod.mk_zero_zero] using h

private theorem main_dist (z w : (S × V) × (S × V)) :
    dist (A.stable z.1.1, A.unstable.symm z.2.2) (A.stable w.1.1, A.unstable.symm w.2.2) ≤
      A.rate * dist z w := by
  have hs : dist z.1.1 w.1.1 ≤ dist z w := by
    simp only [Prod.dist_eq]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hu : dist z.2.2 w.2.2 ≤ dist z w := by
    simp only [Prod.dist_eq]
    exact (le_max_right _ _).trans (le_max_right _ _)
  rw [Prod.dist_eq]
  apply max_le
  · rw [dist_eq_norm, ← map_sub]
    exact (A.stable.le_opNorm _).trans (mul_le_mul (le_max_left _ _)
      (by rwa [← dist_eq_norm]) (norm_nonneg _) A.rate_nonneg)
  · rw [dist_eq_norm, ← map_sub]
    exact (A.unstable.symm.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul
      (le_max_right _ _) (by rwa [← dist_eq_norm]) (norm_nonneg _) A.rate_nonneg)

/-- A derivative bound on an ordinary forward expression gives
the contraction estimate on two successive displacements. -/
theorem mixed_lipschitz {R ε : ℝ} (hε : 0 ≤ ε) {Q : S × V → S × V}
    (hd : ∀ v ∈ closedBall 0 R, DifferentiableAt ℝ Q v)
    (he : ∀ v ∈ closedBall 0 R, ‖fderiv ℝ Q v - A.linear‖ ≤ ε)
    {z w : (S × V) × (S × V)} (hz : z ∈ closedBall 0 R) (hw : w ∈ closedBall 0 R) :
    dist (A.mixed Q z) (A.mixed Q w) ≤ (A.rate + ε) * dist z w := by
  have h₁ {t : (S × V) × (S × V)} (ht : t ∈ closedBall 0 R) : t.1 ∈ closedBall 0 R := by
    rw [mem_closedBall, Prod.dist_eq] at ht
    exact mem_closedBall.mpr (le_of_max_le_left ht)
  have h := (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le'
    hd he (h₁ hw) (h₁ hz)
  rw [add_mul]
  unfold mixed
  refine (dist_add_add_le _ _ _ _).trans (add_le_add (A.main_dist z w)
    ((A.correct_dist _ _).trans ?_))
  rw [dist_eq_norm, sub_sub_sub_comm, ← map_sub]
  exact h.trans (mul_le_mul_of_nonneg_left
    (by rw [← dist_eq_norm, Prod.dist_eq (x := z)]; exact le_max_left _ _) hε)

variable {X : Type*} [TopologicalSpace X]

/-- Produce the split equation using the ordinary map in moving charts.
The bound on its constant term passes unchanged to the split equation. -/
theorem split {f g : X ≃ₜ X} {p : X → S × V → X} {R ε : ℝ}
    (hR : 0 < R) (hε : 0 ≤ ε) (hk : A.rate + ε < 1)
    (Q : X → S × V → S × V)
    (hc : ContinuousOn (uncurry Q) (univ ×ˢ closedBall 0 R))
    (hd : ∀ x, ∀ v ∈ closedBall 0 R, DifferentiableAt ℝ (Q x) v)
    (he : ∀ x, ∀ v ∈ closedBall 0 R, ‖fderiv ℝ (Q x) v - A.linear‖ ≤ ε)
    (hq : ∀ x, ∀ v ∈ closedBall 0 R, ∀ w ∈ closedBall 0 R,
      g (p x v) = p (f x) w ↔ Q x v = w) :
    ∃ D : SplitEquation p f g R (A.rate + ε), ∀ x, ‖D.step x 0‖ ≤ ‖Q x 0‖ := by
  have fst {z : (S × V) × (S × V)} (hz : z ∈ closedBall 0 R) :
      z.1 ∈ closedBall 0 R ∧ z.2 ∈ closedBall 0 R := by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hz
    exact hz
  refine ⟨⟨fun x ↦ A.mixed (Q x), hR, add_nonneg A.rate_nonneg hε, hk, ?_,
    fun x _ hz _ hw ↦ A.mixed_lipschitz hε (hd x) (he x) hz hw, ?_⟩, fun x ↦ A.origin (Q x)⟩
  · have hq' : ContinuousOn (fun z : X × ((S × V) × (S × V)) ↦ Q z.1 z.2.1)
        (univ ×ˢ closedBall 0 R) :=
      hc.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
        (fun _ hz ↦ ⟨mem_univ _, (fst hz.2).1⟩)
    have hu := hq'.sub (A.linear.continuous.comp continuous_snd.fst).continuousOn
    exact ((A.stable.continuous.comp continuous_snd.fst.fst).prodMk
      (A.unstable.symm.continuous.comp continuous_snd.snd.snd)).continuousOn.add
        (hu.fst.prodMk (A.unstable.symm.continuous.comp_continuousOn hu.snd).neg)
  · intro x z hz
    exact (hq x _ (fst hz).1 _ (fst hz).2).trans (A.equation (Q x) z)

end BlockModel

end SmoothDynamics.RankOne
