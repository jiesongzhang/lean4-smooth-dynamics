/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarsePeriodicGlobal
public import SmoothDynamics.RankOne.CoarseOriginal
import SmoothDynamics.RankOne.HigherChainRule
import SmoothDynamics.RankOne.DensePlaques
import Mathlib.Tactic.Choose

/-!
# Smoothness of the extended stable charts

The common return time for each bounded disk gives a single smooth
expression for the entire family on that disk. Uniform bounds for all
derivatives pass through this expression. Joint continuity of the values
then gives joint continuity of the derivatives of every smooth test.
-/

@[expose] public section

open Filter Function Metric Set Topology
open Bundle Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

universe u

section Bounds

variable {X E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {r s : ℝ} {f : X → E → V} {g : X → V → W}

/-- Uniform bounds for a family, on the entire indicated open disk. -/
structure SmoothDisk (f : X → E → V) (r : ℝ) : Prop where
  smooth : ∀ x z, ‖z‖ < r → ContDiffAt ℝ ∞ (f x) z
  bound : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x z, ‖z‖ < r → ‖iteratedFDeriv ℝ k (f x) z‖ ≤ C

namespace SmoothDisk

theorem reindex (hf : SmoothDisk f r) {Y : Type*} (σ : Y → X) :
    SmoothDisk (fun y ↦ f (σ y)) r := by
  refine ⟨fun y ↦ hf.smooth (σ y), fun k ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := hf.bound k
  exact ⟨C, hC, fun y ↦ h (σ y)⟩

theorem comp (hg : SmoothDisk g s) (hf : SmoothDisk f r)
    (hm : ∀ x z, ‖z‖ < r → ‖f x z‖ < s) : SmoothDisk (fun x ↦ g x ∘ f x) r := by
  refine ⟨fun x z hz ↦ (hg.smooth x _ (hm x z hz)).comp z (hf.smooth x z hz), fun k ↦ ?_⟩
  choose A hA a using hg.bound
  choose B _ b using hf.bound
  let C := ∑ p : OrderedFinpartition k, A p.length * ∏ j, B (p.partSize j)
  refine ⟨max 1 C, lt_max_of_lt_left zero_lt_one, fun x z hz ↦ ?_⟩
  refine (chain_rule_norm_sum k (hg.smooth x _ (hm x z hz)) (hf.smooth x z hz)).trans
    (le_max_of_le_right (Finset.sum_le_sum ?_))
  intro p _
  apply mul_le_mul (a p.length x _ (hm x z hz)) _
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (hA _).le
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ b _ x z hz

theorem congr {f' : X → E → V} (hf : SmoothDisk f r)
    (h : ∀ x z, ‖z‖ < r → f' x =ᶠ[𝓝 z] f x) : SmoothDisk f' r := by
  refine ⟨fun x z hz ↦ (hf.smooth x z hz).congr_of_eventuallyEq (h x z hz), fun k ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.bound k
  refine ⟨C, hC, fun x z hz ↦ ?_⟩
  rw [((h x z hz).iteratedFDeriv ℝ k).self_of_nhds]
  exact hb x z hz

theorem of_continuous [MetricSpace X] [CompactSpace X] [ProperSpace E]
    (hs : ∀ x, ContDiff ℝ ∞ (f x))
    (hc : ∀ k : ℕ, Continuous (fun a : X × E ↦ iteratedFDeriv ℝ k (f a.1) a.2)) :
    SmoothDisk f r := by
  refine ⟨fun x _ _ ↦ (hs x).contDiffAt, fun k ↦ ?_⟩
  obtain ⟨C, hb⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : E) r))
    |>.exists_bound_of_continuousOn (hc k).continuousOn
  refine ⟨max 1 C, lt_max_of_lt_left zero_lt_one, fun x z hz ↦ ?_⟩
  exact le_max_of_le_right (hb (x, z) ⟨mem_univ _, mem_closedBall.mpr
    (by rw [dist_zero_right]; exact hz.le)⟩)

theorem identity [ProperSpace E] : SmoothDisk (fun _ : X ↦ @id E) r := by
  refine ⟨fun _ _ _ ↦ contDiffAt_id, fun k ↦ ?_⟩
  have h : ContDiff ℝ ∞ (@id E) := contDiff_id
  obtain ⟨C, hb⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn
    (h.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn
  refine ⟨max 1 C, lt_max_of_lt_left zero_lt_one, fun _ z hz ↦ ?_⟩
  exact le_max_of_le_right (hb z (mem_closedBall.mpr (by rw [dist_zero_right]; exact hz.le)))

end SmoothDisk

end Bounds

section Continuity

variable {X : Type*} {E W : Type u} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [ProperSpace E] [CompleteSpace W]
    {f : X → E → W}

/-- Uniform bounds on all disks and joint continuity of values suffice. -/
theorem continuous_of_smooth_disks (hf : ∀ r : ℝ, SmoothDisk f r)
    (hj : Continuous (uncurry f)) (k : ℕ) :
    Continuous (fun a : X × E ↦ iteratedFDeriv ℝ k (f a.1) a.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x, z⟩
  let r := ‖z‖ + 1
  choose C _ hC using (hf r).bound
  have h : DensePlaques f univ (ball (0 : E) r) C := by
    refine DensePlaques.of_continuousAt dense_univ isOpen_ball
      (fun _ _ _ ↦ hj.continuousAt) (fun y _ w hw ↦ ?_) (fun j _ y _ w hw ↦ ?_)
    · exact (hf r).smooth y w (by rwa [mem_ball, dist_zero_right] at hw)
    · exact hC j y w (by rwa [mem_ball, dist_zero_right] at hw)
  exact h.continuousAt_iteratedFDeriv k x (mem_ball.mpr
    (by rw [dist_zero_right]; exact lt_add_one _))

end Continuity

namespace ContractingCoordinates

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {c : X → E → E}
    (C : ContractingCoordinates c) (hc : ∀ r : ℝ, SmoothDisk c r)

include C hc

theorem smooth_along (F : X ≃ₜ X) (n : ℕ) (r : ℝ) : SmoothDisk (along F c n) r := by
  have hm (k : ℕ) (x : X) (z : E) (hz : ‖z‖ < r) : ‖along F c k x z‖ < r := by
    induction k with
    | zero => exact hz
    | succ k ih => exact C.preserves ih _
  induction n with
  | zero => exact SmoothDisk.identity
  | succ n ih => exact ((hc r).reindex (F^[n])).comp ih (hm n)

theorem immersion_along (hi : ∀ x z, Injective (fderiv ℝ (c x) z))
    (F : X ≃ₜ X) (n : ℕ) (x : X) (z : E) :
    Injective (fderiv ℝ (along F c n x) z) := by
  induction n with
  | zero =>
    change Injective (fderiv ℝ (@id E) z)
    rw [fderiv_id]
    exact injective_id
  | succ n ih =>
    have h₁ := (C.smooth_along hc F n (‖z‖ + 1)).smooth x z (lt_add_one _)
    have h₂ := (hc (‖along F c n x z‖ + 1)).smooth (F^[n] x) _ (lt_add_one _)
    change Injective (fderiv ℝ (c (F^[n] x) ∘ along F c n x) z)
    rw [fderiv_comp z (h₂.differentiableAt (by simp)) (h₁.differentiableAt (by simp))]
    exact (hi _ _).comp ih

end ContractingCoordinates

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

section Extension

variable {X E H : Type*} {J W : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace X] [ChartedSpace H X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup J] [NormedSpace ℝ J] {p P : X → J → X} {e : X → W}
    {F : X ≃ₜ X} {c : X → J → J} {r : ℝ}

/-- The differentiable hypotheses for a local stable chart and its
extended change of coordinates. All tests on the chart are local. -/
structure SmoothLocalStable (I : ModelWithCorners ℝ E H) (e : X → W)
    (F : X ≃ₜ X) (p : X → J → X) (c : X → J → J) (r : ℝ) : Prop
    extends LocalStable F p c r where
  forward : ContMDiff I I ∞ F
  backward : ContMDiff I I ∞ F.symm
  coordinates : ∀ R : ℝ, SmoothDisk c R
  linear : ∀ x z, Injective (fderiv ℝ (c x) z)
  smooth : ∀ x z, ‖z‖ < r → ContMDiffAt 𝓘(ℝ, J) I ∞ (p x) z
  injective : ∀ x z, ‖z‖ < r → Injective (fderiv ℝ (e ∘ p x) z)
  test : ∀ φ : X → W, ContMDiff I 𝓘(ℝ, W) ∞ φ → SmoothDisk (fun x ↦ φ ∘ p x) r

namespace SmoothLocalStable

variable (S : SmoothLocalStable I e F p c r)
    (hP : ∀ x z (n : ℕ), ‖along F c n x z‖ < r →
      F^[n] (P x z) = p (F^[n] x) (along F c n x z))

omit [NormedSpace ℝ J] in
include hP in
private theorem germ {R : ℝ} {n : ℕ} (hn : ∀ x z, ‖z‖ ≤ R → ‖along F c n x z‖ < r)
    (x : X) (z : J) (hz : ‖z‖ < R) :
    P x =ᶠ[𝓝 z] F.symm^[n] ∘ p (F^[n] x) ∘ along F c n x := by
  have hnz : ∀ᶠ w in 𝓝 z, ‖w‖ < R := continuousAt_id.norm.eventually (gt_mem_nhds hz)
  filter_upwards [hnz] with w hw
  exact LocalStable.expression hP x w n (hn x w hw.le)

variable [ProperSpace J]
include S hP

theorem smooth_extension (x : X) : ContMDiff 𝓘(ℝ, J) I ∞ (P x) := by
  intro z
  obtain ⟨n, hn⟩ := (S.step.small_along F (‖z‖ + 1) S.pos).exists
  have ha := (S.step.smooth_along S.coordinates F n (‖z‖ + 1)).smooth x z (lt_add_one _)
  have hp := S.smooth (F^[n] x) _ (hn x z (lt_add_one _).le)
  have hh := hp.comp z (contMDiffAt_iff_contDiffAt.mpr ha)
  exact (((S.backward.iterate n) _).comp z hh).congr_of_eventuallyEq
    (germ hP hn x z (lt_add_one _))

theorem disk_extension {φ : X → W} (hφ : ContMDiff I 𝓘(ℝ, W) ∞ φ) (R : ℝ) :
    SmoothDisk (fun x ↦ φ ∘ P x) R := by
  obtain ⟨n, hn⟩ := (S.step.small_along F R S.pos).exists
  have h := (S.test _ (hφ.comp (S.backward.iterate n))).reindex (F^[n])
  apply (h.comp (S.step.smooth_along S.coordinates F n R) (fun x z hz ↦ hn x z hz.le)).congr
  intro x z hz
  filter_upwards [germ hP hn x z hz] with w hw
  exact congrArg φ hw

theorem derivatives [CompleteSpace W] {φ : X → W} (hφ : ContMDiff I 𝓘(ℝ, W) ∞ φ) (k : ℕ) :
    Continuous (fun a : X × J ↦ iteratedFDeriv ℝ k (φ ∘ P a.1) a.2) :=
  continuous_of_smooth_disks (S.disk_extension hP hφ)
    (hφ.continuous.comp (S.toLocalStable.joint_extension hP)) k

/-- If the local stable chart and the step are immersions, the
extension stays immersed at every point of the parameter space. -/
theorem immersion_extension (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    (hi : ∀ y, Injective (mfderiv I 𝓘(ℝ, W) e y)) (x : X) (z : J) :
    Injective (fderiv ℝ (e ∘ P x) z) := by
  obtain ⟨n, hn⟩ := (S.step.small_along F (‖z‖ + 1) S.pos).exists
  have hz := hn x z (lt_add_one _).le
  have ha := (S.step.smooth_along S.coordinates F n (‖z‖ + 1)).smooth x z (lt_add_one _)
  have hp := (S.test e he).smooth (F^[n] x) _ hz
  have hnear : (e ∘ F^[n]) ∘ P x =ᶠ[𝓝 z] (e ∘ p (F^[n] x)) ∘ along F c n x := by
    have hnz : ∀ᶠ w in 𝓝 z, ‖w‖ < ‖z‖ + 1 :=
      continuousAt_id.norm.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [hnz] with w hw
    exact congrArg e (hP x w n (hn x w hw.le))
  have h (φ : X → W) (hφ : ContMDiff I 𝓘(ℝ, W) ∞ φ) :
      fderiv ℝ (φ ∘ P x) z =
        (mfderiv I 𝓘(ℝ, W) φ (P x z)).comp (mfderiv 𝓘(ℝ, J) I (P x) z) := by
    have hh := mfderiv_comp z (hφ.mdifferentiable (by simp) _)
      ((S.smooth_extension hP x).mdifferentiable (by simp) z)
    rwa [mfderiv_eq_fderiv] at hh
  have hj : Injective (fderiv ℝ ((e ∘ F^[n]) ∘ P x) z) := by
    rw [hnear.fderiv_eq, fderiv_comp z (hp.differentiableAt (by simp))
      (ha.differentiableAt (by simp))]
    exact (S.injective (F^[n] x) _ hz).comp (S.step.immersion_along S.coordinates S.linear F n x z)
  rw [h _ (he.comp (S.forward.iterate n))] at hj
  rw [h _ he]
  intro v w hv
  apply hj
  exact congrArg (mfderiv I 𝓘(ℝ, W) (e ∘ F^[n]) (P x z)) (hi _ hv)

theorem tangent
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hi : ∀ y, Injective (mfderiv I 𝓘(ℝ, W) e y))
    (x : X) (hx : P x 0 = x) :
    centerTangent I (P x) hx = centerTangent I (p x) (S.zero x) := by
  have h : e ∘ P x =ᶠ[𝓝 (0 : J)] e ∘ p x := by
    filter_upwards [ball_mem_nhds (0 : J) S.pos] with z hz
    exact congrArg e (hP x z 0 (by rwa [mem_ball, dist_zero_right] at hz))
  ext v
  apply hi x
  rw [centerTangent_test hx (S.smooth_extension hP x 0) he,
    centerTangent_test (S.zero x) (S.smooth x 0 (by rw [norm_zero]; exact S.pos)) he,
    h.fderiv_eq]

end SmoothLocalStable

end Extension

section Assembly

variable {X E H : Type*} {W : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace X] [ChartedSpace H X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [IsManifold I ∞ X] {e : X → W}
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [CompactSpace X] {ι : Type*} [Fintype ι] {J : ι → Type u}
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]
    [∀ i, FiniteDimensional ℝ (J i)] {p : ∀ i, X → J i → X}
    {F : ι → X ≃ₜ X} {c : ∀ i, X → J i → J i} {r : ι → ℝ}

/-- The original atlas including its direct sum, and the global
stable orbit tests, constructed simultaneously from local data. -/
theorem original_of_local (S : ∀ i, SmoothLocalStable I e (F i) (p i) (c i) (r i))
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x))
    (hd : ∀ x, Bijective (assembleFrame J (fun i ↦ centerTangent I (p i x) ((S i).zero x)))) :
    ∃ P : ∀ i, X → J i → X, Original I e P ∧ (∀ i, StableAtlas (F i) (P i)) ∧
      (∀ i x z, ‖z‖ < r i → P i x z = p i x z) ∧
      (∀ i x z, F i (P i x z) = P i (F i x) (c i x z)) := by
  let : ∀ i, ProperSpace (J i) := fun i ↦ FiniteDimensional.proper ℝ (J i)
  choose P hP using fun i ↦ (S i).toLocalStable.exists_extension
  have h (i : ι) := (S i).toLocalStable.global_atlas (hP i)
  refine ⟨P, ?_, h, fun i x z hz ↦ hP i x z 0 hz,
    fun i ↦ (S i).toLocalStable.covariance (hP i)⟩
  refine ⟨he, hi, fun i ↦ (h i).zero, fun i ↦ (S i).smooth_extension (hP i),
    fun i ↦ (h i).joint, fun i _ hφ ↦ (S i).derivatives (hP i) hφ,
    fun i ↦ (S i).immersion_extension (hP i) he hi, fun x ↦ ?_⟩
  have hh : (fun i ↦ centerTangent I (P i x) ((h i).zero x)) =
      (fun i ↦ centerTangent I (p i x) ((S i).zero x)) :=
    funext fun i ↦ (S i).tangent (hP i) he hi x ((h i).zero x)
  rw [hh]
  exact hd x

end Assembly

end SmoothDynamics.RankOne.Coarse
