/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# The fixed point argument for a small conjugacy

Given source and target homeomorphisms, solve the conjugacy equation
in moving product charts over the source. The forward stable equation
is evaluated at the previous point, the backward unstable equation at
the current point. Both use the same contraction constant.
-/

@[expose] public section

open Metric Set Filter Function Topology
open scoped NNReal

namespace SmoothDynamics.RankOne

variable {X S V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup S] [NormedAddCommGroup V]

/-- A mixed equation in stable and unstable coordinates. The input
is the pair of successive displacements. The output consists of
the new stable and old unstable coordinates. -/
structure SplitEquation (p : X → S × V → X) (f g : X ≃ₜ X) (R k : ℝ) where
  step : X → (S × V) × (S × V) → S × V
  radius : 0 < R
  nonneg : 0 ≤ k
  rate : k < 1
  regular : ContinuousOn (uncurry step) (univ ×ˢ closedBall 0 R)
  contract : ∀ x, ∀ z ∈ closedBall 0 R, ∀ w ∈ closedBall 0 R,
    dist (step x z) (step x w) ≤ k * dist z w
  equation : ∀ x, ∀ z ∈ closedBall 0 R,
    g (p x z.1) = p (f x) z.2 ↔ step x z = (z.2.1, z.1.2)

namespace SplitEquation

variable {p : X → S × V → X} {f g : X ≃ₜ X} {R k r : ℝ} (A : SplitEquation p f g R k)

private theorem pair_mem {u v : S × V} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (hr : r ≤ R) :
    (u, v) ∈ closedBall (0 : (S × V) × (S × V)) R := by
  rw [mem_closedBall, dist_zero_right, Prod.norm_def]
  exact (max_le hu hv).trans hr

/-- A small displacement at zero suffices for invariance of a
closed ball of sections. -/
theorem maps_ball (h0 : ∀ x, ‖A.step x 0‖ ≤ (1 - k) * r) (hr : r ≤ R)
    (x : X) (z : (S × V) × (S × V)) (hz : ‖z‖ ≤ r) : ‖A.step x z‖ ≤ r := by
  have hm : z ∈ closedBall 0 R := by simpa [mem_closedBall] using hz.trans hr
  have h := A.contract x z hm 0 (mem_closedBall_self A.radius.le)
  rw [dist_zero_right, dist_eq_norm] at h
  have he := h.trans (mul_le_mul_of_nonneg_left hz A.nonneg)
  exact (norm_le_norm_sub_add _ (A.step x 0)).trans (by linarith only [he, h0 x])

include A in
/-- A solution is unique among all bounded sections, even without
continuity of the displacements. -/
theorem unique {u v : X → S × V} (hu : ∀ x, ‖u x‖ ≤ R) (hv : ∀ x, ‖v x‖ ≤ R)
    (he : Semiconj (fun x ↦ p x (u x)) f g) (he' : Semiconj (fun x ↦ p x (v x)) f g) :
    u = v := by
  have improve {C : ℝ} (hC : ∀ x, dist (u x) (v x) ≤ C) :
      ∀ x, dist (u x) (v x) ≤ k * C := by
    have hs (x : X) : dist ((u (f x)).1, (u x).2) ((v (f x)).1, (v x).2) ≤ k * C := by
      have hx := pair_mem (hu x) (hu (f x)) le_rfl
      have hy := pair_mem (hv x) (hv (f x)) le_rfl
      rw [← (A.equation x _ hx).mp (he x).symm, ← (A.equation x _ hy).mp (he' x).symm]
      apply (A.contract x _ hx _ hy).trans
      exact mul_le_mul_of_nonneg_left (by rw [Prod.dist_eq]; exact max_le (hC x) (hC _)) A.nonneg
    intro x
    have h₁ := hs (f.symm x)
    have h₂ := hs x
    rw [f.apply_symm_apply, Prod.dist_eq] at h₁
    rw [Prod.dist_eq] at h₂ ⊢
    exact max_le (le_of_max_le_left h₁) (le_of_max_le_right h₂)
  have h (n : ℕ) : ∀ x, dist (u x) (v x) ≤ k ^ n * (R + R) := by
    induction n with
    | zero =>
      intro x
      rw [pow_zero, one_mul, dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add (hu x) (hv x))
    | succ n ih => rw [pow_succ', mul_assoc]; exact improve ih
  funext x
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one A.nonneg A.rate).mul_const (R + R)
  rw [zero_mul] at ht
  exact dist_le_zero.mp (ge_of_tendsto ht (Eventually.of_forall fun n ↦ h n x))

variable [CompactSpace X]

private theorem point_bound (u : closedBall (0 : C(X, S × V)) r) (x : X) : ‖u.val x‖ ≤ r := by
  have h := mem_closedBall.mp u.property
  rw [dist_zero_right] at h
  exact (u.val.norm_coe_le_norm x).trans h

/-- The simultaneous displacement before the stable coordinate is
shifted back one step. -/
private noncomputable def mixed (hr : r ≤ R) (u : closedBall (0 : C(X, S × V)) r) :
    C(X, S × V) where
  toFun x := A.step x (u.val x, u.val (f x))
  continuous_toFun := A.regular.comp_continuous
    (continuous_id.prodMk (u.val.continuous.prodMk (u.val.continuous.comp f.continuous)))
    (fun x ↦ ⟨mem_univ _, pair_mem (point_bound u x) (point_bound u (f x)) hr⟩)

private noncomputable def transform (hr : r ≤ R)
    (h0 : ∀ x, ‖A.step x 0‖ ≤ (1 - k) * r) (u : closedBall (0 : C(X, S × V)) r) :
    closedBall (0 : C(X, S × V)) r := by
  let t := A.mixed hr u
  let v : C(X, S × V) :=
    ⟨fun x ↦ ((t (f.symm x)).1, (t x).2),
      (t.continuous.comp f.symm.continuous).fst.prodMk t.continuous.snd⟩
  refine ⟨v, ?_⟩
  have h (x : X) : ‖t x‖ ≤ r :=
    A.maps_ball h0 hr x (u.val x, u.val (f x))
      (by rw [Prod.norm_def]; exact max_le (point_bound u x) (point_bound u (f x)))
  have hr0 := dist_nonneg.trans (mem_closedBall.mp u.property)
  rw [mem_closedBall, dist_zero_right]
  apply (ContinuousMap.norm_le v hr0).mpr
  intro x
  have h₁ := h (f.symm x)
  have h₂ := h x
  rw [Prod.norm_def] at h₁ h₂ ⊢
  exact max_le (le_of_max_le_left h₁) (le_of_max_le_right h₂)

private theorem contracting (hr : r ≤ R) (h0 : ∀ x, ‖A.step x 0‖ ≤ (1 - k) * r) :
    ContractingWith ⟨k, A.nonneg⟩ (A.transform hr h0) := by
  refine ⟨A.rate, LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  have h (x : X) : dist (A.mixed hr u x) (A.mixed hr v x) ≤ k * dist u v := by
    have h₁ := pair_mem (point_bound u x) (point_bound u (f x)) hr
    have h₂ := pair_mem (point_bound v x) (point_bound v (f x)) hr
    apply (A.contract x _ h₁ _ h₂).trans
    refine mul_le_mul_of_nonneg_left ?_ A.nonneg
    rw [Prod.dist_eq, Subtype.dist_eq]
    exact max_le (ContinuousMap.dist_apply_le_dist _) (ContinuousMap.dist_apply_le_dist _)
  change dist (A.transform hr h0 u).val (A.transform hr h0 v).val ≤ k * dist u v
  apply (ContinuousMap.dist_le (mul_nonneg A.nonneg dist_nonneg)).mpr
  intro x
  have h₁ := h (f.symm x)
  have h₂ := h x
  rw [Prod.dist_eq] at h₁ h₂ ⊢
  exact max_le (le_of_max_le_left h₁) (le_of_max_le_right h₂)

/-- Solve the conjugacy equation on continuous sections. -/
theorem exists_section [CompleteSpace S] [CompleteSpace V]
    (hr0 : 0 ≤ r) (hr : r ≤ R) (h0 : ∀ x, ‖A.step x 0‖ ≤ (1 - k) * r) :
    ∃ u : C(X, S × V), (∀ x, ‖u x‖ ≤ r) ∧ Semiconj (fun x ↦ p x (u x)) f g := by
  let D := closedBall (0 : C(X, S × V)) r
  let := (⟨⟨0, mem_closedBall_self hr0⟩⟩ : Nonempty D)
  let : IsClosed D := isClosed_closedBall
  let u := ContractingWith.fixedPoint _ (A.contracting hr h0)
  have hu : A.transform hr h0 u = u := (A.contracting hr h0).fixedPoint_isFixedPt
  refine ⟨u.val, point_bound u, fun x ↦ ?_⟩
  have hm := pair_mem (point_bound u x) (point_bound u (f x)) hr
  apply Eq.symm
  apply (A.equation x _ hm).mpr
  have he (y : X) : ((A.mixed hr u (f.symm y)).1, (A.mixed hr u y).2) = u.val y :=
    congrArg (fun w : D ↦ w.val y) hu
  have h₁ := congrArg Prod.fst (he (f x))
  rw [f.symm_apply_apply] at h₁
  have h₂ := congrArg Prod.snd (he x)
  exact Prod.ext h₁ h₂

end SplitEquation

end SmoothDynamics.RankOne
