/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith

/-!
# A uniform gap for the derivatives of factor maps

In §9.2 the conjugacy doubles the vertical variable near one point and
is the identity near another. For any candidate factor, equivariance
and the dense orbit force the two derivatives to differ by a factor
of two. The construction of the conjugacies is a separate step.
-/

@[expose] public section

open Function Set Filter Topology

namespace SmoothDynamics.RankOne

variable {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace Y] [TopologicalSpace Z]

/-- In local coordinates the derivative on a slice stays in the
open unit ball about the identity. Its image is therefore open. -/
theorem slice_open_of_near_id {p : Y → Z} (hp : Continuous p)
    (e : Y → E → Y) (e₀ : ∀ y, e y 0 = y) (he : ∀ y, ContinuousAt (e y) 0)
    (u : Z → OpenPartialHomeomorph Z E) (hu : ∀ z, z ∈ (u z).source)
    (D : Y → E →L[ℝ] E)
    (hd : ∀ y, HasStrictFDerivAt (fun v ↦ u (p y) (p (e y v))) (D y) 0)
    (h : ∀ y, ‖D y - ContinuousLinearMap.id ℝ E‖ < 1) : IsOpenMap p := by
  let := FiniteDimensional.completeSpace ℝ E
  refine isOpenMap_iff_nhds_le.mpr fun y ↦ ?_
  have hi : LinearMap.ker (D y).toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun v hv ↦ ?_
    by_contra hn
    have hb := (D y - ContinuousLinearMap.id ℝ E).le_opNorm v
    change D y v = 0 at hv
    simp only [sub_apply, ContinuousLinearMap.id_apply, hv,
      zero_sub, norm_neg] at hb
    exact (not_lt_of_ge hb) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) (h y))
  have hr := LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hi))
  let c := u (p y)
  have hc : p y ∈ c.source := hu _
  have hf : Tendsto (e y) (𝓝 0) (𝓝 y) := by
    simpa only [ContinuousAt, e₀] using he y
  have hg : Tendsto (p ∘ e y) (𝓝 0) (𝓝 (p y)) := (hp.tendsto _).comp hf
  have hm : map (c ∘ (p ∘ e y)) (𝓝 0) = 𝓝 (c (p y)) := by
    simpa only [comp_def, e₀, c] using (hd y).map_nhds_eq_of_surj hr
  have heq : (c.symm ∘ (c ∘ (p ∘ e y))) =ᶠ[𝓝 0] p ∘ e y :=
    hg.eventually (c.eventually_left_inverse hc)
  calc
    𝓝 (p y) = map c.symm (𝓝 (c (p y))) := by
      rw [c.symm.map_nhds_eq (c.map_source hc), c.left_inv hc]
    _ = map (p ∘ e y) (𝓝 0) := by rw [← hm, map_map, map_congr heq]
    _ ≤ map p (𝓝 y) := by rw [← map_map]; exact map_mono hf

variable {X : Type*} [TopologicalSpace X] [CompactSpace Y] [T2Space Z] [PreconnectedSpace Z]

/-- The generator on the base fixes the entire image of the fixed
slice. If that slice maps openly, the generator is trivial and the
pulled-back projection is constant along each horizontal copy. -/
theorem factor_on_fixed_slice {H : X → Y → Y} {π : X → Y → Z}
    {B : Z → Z} {L : X → X} {o a : X} (ho : L o = o)
    (ha : DenseRange fun n : ℕ ↦ L^[n] a)
    (hc : ∀ y, Continuous fun x ↦ π x (H x y)) (hp : Continuous (π o))
    (hs : Surjective (H o)) (hop : IsOpenMap (π o))
    (he : ∀ x y, π (L x) (H (L x) y) = B (π x (H x y))) :
    ∀ x y, π x (H x y) = π o (H o y) := by
  intro x y
  let : Nonempty Y := ⟨y⟩
  have hπ : Surjective (π o) := range_eq_univ.mp
    (IsClopen.eq_univ ⟨(isCompact_range hp).isClosed, hop.isOpen_range⟩ (range_nonempty _))
  have hb (z : Z) : B z = z := by
    obtain ⟨w, rfl⟩ := hπ z
    obtain ⟨v, rfl⟩ := hs w
    simpa only [ho] using (he o v).symm
  have hconst : (fun t ↦ π t (H t y)) = fun _ ↦ π a (H a y) := by
    apply ha.equalizer (hc y) continuous_const
    funext n
    change π (L^[n] a) (H (L^[n] a) y) = π a (H a y)
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', he, hb, ih]
  exact (congrFun hconst x).trans (congrFun hconst o).symm

/-- No equivariant projection can be uniformly closer than one third
to the identity in its vertical derivatives. The source charts are
centered at zero and the target charts depend only on the image point. -/
theorem projection_derivative_gap [Nontrivial E] {H : X → Y → Y} {π : X → Y → Z}
    {B : Z → Z} {L : X → X} {o a b : X} (ho : L o = o)
    (ha : DenseRange fun n : ℕ ↦ L^[n] a)
    (hc : ∀ y, Continuous fun x ↦ π x (H x y)) (hp : Continuous (π o))
    (hs : Surjective (H o)) (hπ : ∀ x y, π (L x) (H (L x) y) = B (π x (H x y)))
    (e : Y → E → Y) (e₀ : ∀ y, e y 0 = y) (he : ∀ y, ContinuousAt (e y) 0)
    (u : Z → OpenPartialHomeomorph Z E) (hu : ∀ z, z ∈ (u z).source)
    (D : X → Y → E →L[ℝ] E)
    (hd : ∀ x y, HasStrictFDerivAt (fun v ↦ u (π x y) (π x (e y v))) (D x y) 0)
    (y : Y) (h₂ : ∀ᶠ v in 𝓝 0, H o (e y v) = e y ((2 : ℝ) • v))
    (h₁ : ∀ᶠ v in 𝓝 0, H b (e y v) = e y v) :
    ∃ x z, 1 / 3 ≤ ‖D x z - ContinuousLinearMap.id ℝ E‖ := by
  by_contra! hn
  have hop := slice_open_of_near_id hp e e₀ he u hu (D o) (hd o)
    (fun z ↦ (hn o z).trans (by norm_num))
  have h := factor_on_fixed_slice ho ha hc hp hs hop hπ
  have hh : ∀ᶠ v in 𝓝 0, π b (e y v) = π o (e y ((2 : ℝ) • v)) := by
    filter_upwards [h₁, h₂] with v h₁' h₂'
    simpa only [h₁', h₂'] using h b (e y v)
  have hy : π b y = π o y := by simpa only [smul_zero, e₀] using hh.self_of_nhds
  let T : E →L[ℝ] E := (2 : ℝ) • ContinuousLinearMap.id ℝ E
  have ht : HasFDerivAt T T 0 := T.hasFDerivAt
  let f := fun v ↦ u (π o y) (π o (e y v))
  have hf : HasFDerivAt f (D o y) (T 0) := by rw [map_zero]; exact (hd o y).hasFDerivAt
  have heq : (fun v ↦ u (π b y) (π b (e y v))) =ᶠ[𝓝 0] f ∘ T := by
    filter_upwards [hh] with v hv
    rw [hy, hv]
    rfl
  have hD : D b y = (2 : ℝ) • D o y := by
    simpa only [T, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] using
      (hd b y).hasFDerivAt.unique ((hf.comp 0 ht).congr_of_eventuallyEq heq)
  let I := ContinuousLinearMap.id ℝ E
  have heI : (D b y - I) - (2 : ℝ) • (D o y - I) = I := by
    rw [hD, smul_sub, two_smul (R := ℝ) I]
    abel
  have hb := norm_sub_le (D b y - I) ((2 : ℝ) • (D o y - I))
  rw [heI, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hb
  unfold I at hb
  rw [ContinuousLinearMap.norm_id] at hb
  linarith [hn b y, hn o y]

end SmoothDynamics.RankOne
