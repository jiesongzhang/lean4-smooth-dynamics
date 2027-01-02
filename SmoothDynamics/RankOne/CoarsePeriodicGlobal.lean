/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarsePeriodicAtlas
public import SmoothDynamics.RankOne.CoarseStep
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-!
# Extending a local stable plaque by iteration

Start with a chart defined on a common small ball and a contracting
coordinate map extended to the parameter space. The local formula
after sufficiently many steps determines the global immersed chart.
All conclusions on bounded disks use a common return time.
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace SmoothDynamics.RankOne.Coarse

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
    {F : X ≃ₜ X} {p P : X → E → X} {c : X → E → E} {r : ℝ}

/-- Controlled extensions of the coordinate changes of local plaques. -/
structure ContractingCoordinates (c : X → E → E) : Prop where
  joint : Continuous (uncurry c)
  bij : ∀ x, Bijective (c x)
  upper : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ x z, ‖c x z‖ ≤ a * ‖z‖
  lower : ∃ K : ℝ, 0 < K ∧ ∀ x z, ‖z‖ ≤ K * ‖c x z‖

/-- Local stable plaques in a fixed parameter space. Only the part of
the coordinate change on the given ball is used in the action law. -/
structure LocalStable (F : X ≃ₜ X) (p : X → E → X) (c : X → E → E) (r : ℝ) : Prop where
  pos : 0 < r
  step : ContractingCoordinates c
  zero : ∀ x, p x 0 = x
  joint : ∀ x z, ‖z‖ < r → ContinuousAt (uncurry p) (x, z)
  inject : ∀ x, InjOn (p x) (ball 0 r)
  cov : ∀ x z, ‖z‖ < r → F (p x z) = p (F x) (c x z)
  capture : ∃ δ : ℝ, 0 < δ ∧ ∀ x y,
    Tendsto (fun n ↦ dist (F^[n] x) (F^[n] y)) atTop (𝓝 0) →
    (∀ n : ℕ, dist (F^[n] x) (F^[n] y) < δ) → ∃ z, ‖z‖ < r ∧ p x z = y

namespace ContractingCoordinates

variable (C : ContractingCoordinates c)

include C

theorem preserves {z : E} (hz : ‖z‖ < r) (x : X) : ‖c x z‖ < r := by
  obtain ⟨_, _, ha, h⟩ := C.upper
  exact ((h _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha.le)).trans_lt hz

theorem joint_along (F : X ≃ₜ X) (n : ℕ) : Continuous (uncurry (along F c n)) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    exact C.joint.comp (((F.continuous.iterate n).comp continuous_fst).prodMk ih)

theorem injective_along (F : X ≃ₜ X) (n : ℕ) (x : X) : Injective (along F c n x) := by
  induction n with
  | zero => exact injective_id
  | succ n ih => exact (C.bij (F^[n] x)).1.comp ih

theorem small_along (F : X ≃ₜ X) (R : ℝ) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ x z, ‖z‖ ≤ R → ‖along F c n x z‖ < r := by
  obtain ⟨a, ha, ha', hc⟩ := C.upper
  have h (n : ℕ) (x : X) (z : E) : ‖along F c n x z‖ ≤ a ^ n * ‖z‖ := by
    induction n with
    | zero => simp [along]
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (hc (F^[n] x) (along F c n x z)).trans (mul_le_mul_of_nonneg_left ih ha.le)
  have ht : Tendsto (fun n : ℕ ↦ a ^ n * R) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha').mul_const R
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with n hn x z hz
  exact ((h _ _ _).trans (mul_le_mul_of_nonneg_left hz (pow_pos ha _).le)).trans_lt hn

end ContractingCoordinates

namespace LocalStable

variable (S : LocalStable F p c r)

include S in
private theorem propagate (x : X) (z : E) (y : X) (n : ℕ) (hn : ‖along F c n x z‖ < r)
    (he : F^[n] y = p (F^[n] x) (along F c n x z)) :
    ∀ᶠ k in atTop, F^[k] y = p (F^[k] x) (along F c k x z) := by
  filter_upwards [eventually_ge_atTop n] with k hk
  suffices ‖along F c k x z‖ < r ∧ F^[k] y = p (F^[k] x) (along F c k x z) from this.2
  induction hk with
  | refl => exact ⟨hn, he⟩
  | @step k _ ih =>
    refine ⟨S.step.preserves ih.1 (F^[k] x), ?_⟩
    rw [iterate_succ_apply', ih.2, S.cov _ _ ih.1, iterate_succ_apply']
    rfl

include S in
/-- A global chart is characterized by its expression at every time
when the transported parameter is inside the original ball. -/
theorem exists_extension : ∃ P : X → E → X, ∀ x z (n : ℕ), ‖along F c n x z‖ < r →
    F^[n] (P x z) = p (F^[n] x) (along F c n x z) := by
  have h (x : X) (z : E) : ∃ y, ∀ᶠ k in atTop, F^[k] y = p (F^[k] x) (along F c k x z) := by
    obtain ⟨n, hn⟩ := (S.step.small_along F ‖z‖ S.pos).exists
    obtain ⟨y, hy⟩ := F.surjective.iterate n (p (F^[n] x) (along F c n x z))
    exact ⟨y, S.propagate x z y n (hn _ _ le_rfl) hy⟩
  choose P hP using h
  refine ⟨P, fun x z n hn ↦ ?_⟩
  obtain ⟨y, hy⟩ := F.surjective.iterate n (p (F^[n] x) (along F c n x z))
  obtain ⟨k, hk, hk'⟩ := ((hP x z).and (S.propagate x z y n hn hy)).exists
  rwa [F.injective.iterate k (hk.trans hk'.symm)]

omit [NormedAddCommGroup E] in
private theorem shifted (F : X ≃ₜ X) (c : X → E → E) (n : ℕ) (x : X) (z : E) :
    along F c (n + 1) x z = along F c n (F x) (c x z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change c (F^[n + 1] x) (along F c (n + 1) x z) =
      c (F^[n] (F x)) (along F c n (F x) (c x z))
    rw [ih]
    rfl

variable (hP : ∀ x z (n : ℕ), ‖along F c n x z‖ < r →
    F^[n] (P x z) = p (F^[n] x) (along F c n x z))

include hP in
theorem expression (x : X) (z : E) (n : ℕ) (hn : ‖along F c n x z‖ < r) :
    P x z = F.symm^[n] (p (F^[n] x) (along F c n x z)) := by
  rw [← hP _ _ _ hn]
  exact (F.toEquiv.leftInverse_symm.iterate n (P x z)).symm

include S hP in
theorem covariance (x : X) (z : E) : F (P x z) = P (F x) (c x z) := by
  obtain ⟨n, hn⟩ := (S.step.small_along F ‖c x z‖ S.pos).exists
  have h := hn (F x) (c x z) le_rfl
  apply F.injective.iterate n
  rw [← iterate_succ_apply, hP _ _ _ (by rw [shifted]; exact h), shifted, hP _ _ _ h]
  rfl

include S hP in
theorem joint_extension : Continuous (uncurry P) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x, z⟩
  obtain ⟨n, hn⟩ := (S.step.small_along F ‖z‖ S.pos).exists
  have h := hn x z le_rfl
  have ha := S.step.joint_along F n
  have he : uncurry P =ᶠ[𝓝 (x, z)] F.symm^[n] ∘ uncurry p ∘
      (fun a : X × E ↦ (F^[n] a.1, along F c n a.1 a.2)) := by
    filter_upwards [ha.norm.continuousAt.eventually (gt_mem_nhds h)] with a ha'
    exact expression hP _ _ _ ha'
  apply ContinuousAt.congr _ he.symm
  let f := fun a : X × E ↦ (F^[n] a.1, along F c n a.1 a.2)
  have hf : Continuous f := ((F.continuous.iterate n).comp continuous_fst).prodMk ha
  have hp : ContinuousAt (uncurry p) (f (x, z)) := S.joint (F^[n] x) _ h
  exact (F.symm.continuous.iterate n).continuousAt.comp
    (hp.comp (x := (x, z)) (f := f) hf.continuousAt)

include S hP in
/-- The local orbit test extends to a stable atlas covering the whole
stable set. No choice of return time remains in the result. -/
theorem global_atlas [CompactSpace X] : StableAtlas F P := by
  obtain ⟨δ, hδ, htest⟩ := S.capture
  have he (x : X) (z : E) (hz : ‖z‖ < r) : P x z = p x z := hP x z 0 hz
  refine StableAtlas.of_local (B := r) F.injective ?_ (S.joint_extension hP) ?_ ?_ hδ ?_ ?_
  · intro x
    exact (he x 0 (by rw [norm_zero]; exact S.pos)).trans (S.zero x)
  · intro x z w h
    obtain ⟨n, hn⟩ := (S.step.small_along F (max ‖z‖ ‖w‖) S.pos).exists
    have hz := hn x z (le_max_left _ _)
    have hw := hn x w (le_max_right _ _)
    apply S.step.injective_along F n x
    apply S.inject (F^[n] x)
    · rwa [mem_ball, dist_zero_right]
    · rwa [mem_ball, dist_zero_right]
    rw [← hP _ _ _ hz, ← hP _ _ _ hw, h]
  · intro R _ ε hε
    have hsmall : ∀ᶠ z in 𝓝 (0 : E), ∀ x ∈ (univ : Set X), dist x (P x z) < ε := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro x _
      have hc : Continuous (fun a : E × X ↦ dist a.2 (P a.2 a.1)) :=
        continuous_snd.dist ((S.joint_extension hP).comp continuous_swap)
      exact hc.continuousAt.eventually (gt_mem_nhds (by
        change dist x (P x 0) < ε
        rw [he _ _ (by rw [norm_zero]; exact S.pos), S.zero, dist_self]
        exact hε))
    obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp hsmall
    filter_upwards [S.step.small_along F R (lt_min S.pos hs)] with n hn x z hz
    have hh := hn x z hz
    rw [hP _ _ _ (lt_min_iff.mp hh).1, ← he _ _ (lt_min_iff.mp hh).1]
    exact hsub (mem_ball.mpr (by rw [dist_zero_right]; exact (lt_min_iff.mp hh).2))
      _ (mem_univ _)
  · intro x y hy hd
    obtain ⟨z, hz, hz'⟩ := htest x y hy hd
    exact ⟨z, hz.le, (he _ _ hz).trans hz'⟩
  · intro R
    obtain ⟨K, hk, hK⟩ := S.step.lower
    refine ⟨K * R, fun x z hz ↦ ?_⟩
    obtain ⟨w, rfl⟩ := (S.step.bij x).2 z
    exact ⟨w, (hK x w).trans (mul_le_mul_of_nonneg_left hz hk.le), S.covariance hP x w⟩

end LocalStable

end SmoothDynamics.RankOne.Coarse
