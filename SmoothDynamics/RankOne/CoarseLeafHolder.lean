/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseChord
public import SmoothDynamics.RankOne.CoarseModulus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

/-!
# From a topological leaf correspondence to a bi-Hölder marking

Observe both manifolds in smooth embedding coordinates. Uniform chord
bounds on bounded parameter disks turn the ambient estimates into
two-point estimates for changes of leaf coordinates.
-/

@[expose] public section

open Bundle Filter Function Set Topology Manifold Metric
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

variable {X : Type*} [MetricSpace X] [CompactSpace X]
    {J W Z V : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Jointly continuous first derivatives and pointwise injectivity, in
ambient coordinates. No bounds or Hölder exponents occur in these data. -/
structure ObservedLeaves (q : X → J → W) : Prop where
  joint : Continuous (uncurry q)
  diff : ∀ x, Differentiable ℝ (q x)
  derivative : Continuous (fun p : X × J ↦ fderiv ℝ (q p.1) p.2)
  immersion : ∀ x z, Injective (fderiv ℝ (q x) z)
  injective : ∀ x, Injective (q x)

variable [FiniteDimensional ℝ J] [FiniteDimensional ℝ Z]

theorem ObservedLeaves.lipschitz {q : X → J → W} (hq : ObservedLeaves q) :
    BoundedHolder q 1 := by
  let := FiniteDimensional.proper ℝ J
  intro r _
  obtain ⟨C, hc⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : J) r))
    |>.exists_bound_of_continuousOn hq.derivative.continuousOn
  refine ⟨|C| + 1, by positivity, fun x u hu w hw ↦ ?_⟩
  rw [Real.rpow_one]
  apply (convex_closedBall (0 : J) r).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hq.diff x z) _ (by rwa [mem_closedBall, dist_zero_right])
    (by rwa [mem_closedBall, dist_zero_right])
  intro z hz
  exact (hc (x, z) ⟨mem_univ _, hz⟩).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

/-- Continuity of the lift is enough to locate the target disk. -/
theorem ObservedLeaves.lift_holder {q : X → J → W} {r : X → Z → V}
    (hq : ObservedLeaves q) (hr : ObservedLeaves r)
    {κ : X → Z → J} (hc : Continuous (uncurry κ)) {θ L : ℝ} (ht : 0 < θ) (hl : 0 < L)
    (h : ∀ x u v, ‖q x (κ x u) - q x (κ x v)‖ ≤ L * ‖r x u - r x v‖ ^ θ) :
    BoundedHolder κ θ := by
  let := FiniteDimensional.proper ℝ Z
  intro R hR
  obtain ⟨B, hb⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : Z) R))
    |>.exists_bound_of_continuousOn hc.continuousOn
  have hB (x) (u : Z) (hu : ‖u‖ ≤ R) : ‖κ x u‖ ≤ B :=
    hb (x, u) ⟨mem_univ _, by rwa [mem_closedBall, dist_zero_right]⟩
  obtain ⟨C, hC, hq'⟩ := lower_chord hq.joint hq.diff hq.derivative hq.immersion hq.injective B
  obtain ⟨D, hD, hd⟩ := hr.lipschitz R hR
  refine ⟨C * (L * D ^ θ), by positivity, fun x u hu v hv ↦ ?_⟩
  have hs := hd x u hu v hv
  rw [Real.rpow_one] at hs
  refine (hq' x _ (hB x u hu) _ (hB x v hv)).trans ?_
  have ht' := Real.rpow_le_rpow (norm_nonneg _) hs ht.le
  rw [Real.mul_rpow hD.le (norm_nonneg _)] at ht'
  rw [mul_assoc C, mul_assoc L]
  exact mul_le_mul_of_nonneg_left ((h x u v).trans
    (mul_le_mul_of_nonneg_left ht' hl.le)) hC.le

section Original

universe u

variable {M H E : Type*} {W' : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    {e : M → W'} {ι : Type*} [Fintype ι] {F : ι → Type u}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] {p : ∀ i, M → F i → M}

/-- Recover the required chart data from the original full leaves. -/
theorem Original.observed_leaves (O : Original I e p) (hj : Injective e)
    (i : ι) (hp : ∀ x, Injective (p i x)) :
    ObservedLeaves (fun x ↦ e ∘ p i x) := by
  let := FiniteDimensional.proper ℝ (F i)
  let := FiniteDimensional.completeSpace ℝ W'
  have hs (x) : ContDiff ℝ ∞ (e ∘ p i x) :=
    contMDiff_iff_contDiff.mp (O.observe.comp (O.smooth i x))
  have hc := O.observe.continuous.comp (O.joint i)
  refine ⟨hc, fun x ↦ (hs x).differentiable (by simp), ?_, O.inject i, fun x ↦ hj.comp (hp x)⟩
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x, z⟩
  let r := ‖z‖ + 1
  choose C hC using fun k ↦ (isCompact_univ.prod (isCompact_closedBall (0 : F i) r))
    |>.exists_bound_of_continuousOn (O.derivatives i e O.observe k).continuousOn
  have hd : DensePlaques (fun x ↦ e ∘ p i x) univ (ball 0 r) C :=
    DensePlaques.of_continuousAt dense_univ isOpen_ball (fun _ _ _ ↦ hc.continuousAt)
      (fun y _ _ _ ↦ (hs y).contDiffAt)
      (fun k _ y _ v hv ↦ hC k (y, v) ⟨mem_univ _, ball_subset_closedBall hv⟩)
  exact hd.continuousAt_fderiv x (by rw [mem_ball, dist_zero_right]; exact lt_add_one _)

end Original

variable {M E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [ChartedSpace H X] [IsManifold I ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    [MetricSpace M] [CompactSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {e : X → W} {d : M → V} {p : X → J → X} {q : X → Z → M}

/-- The leaf correspondence induced by a topological conjugacy gives
the full marking, with one exponent for both directions and all radii. -/
theorem marking_of_conjugacy (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hje : Injective e)
    (hie : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x))
    (hd : ContMDiff I' 𝓘(ℝ, V) ∞ d) (hjd : Injective d)
    (hid : ∀ x, Injective (mfderiv I' 𝓘(ℝ, V) d x))
    {f : X ≃ₘ⟮I, I⟯ X} {g : M ≃ₘ⟮I', I'⟯ M} (hf : IsAnosov I f) (hg : IsAnosov I' g)
    (m : M ≃ₜ X) (hm : Semiconj m g.toEquiv f.toEquiv)
    (hp : ObservedLeaves (fun x ↦ e ∘ p x)) (hq : ObservedLeaves (fun x ↦ d ∘ q x))
    (κ : X → Z ≃ₜ J) (hz : ∀ x, κ x 0 = 0)
    (hc : Continuous (fun a : X × Z ↦ κ a.1 a.2))
    (hc' : Continuous (fun a : X × J ↦ (κ a.1).symm a.2))
    (hk : ∀ x z, m (q x z) = p x (κ x z)) :
    ∃ K : Marking X Z J, K.chart = κ := by
  have hinv : Semiconj m.symm f.toEquiv g.toEquiv := by
    intro x
    apply m.injective
    rw [m.apply_symm_apply, hm (m.symm x), m.apply_symm_apply]
  have h₁ := holder_semiconj hd hjd hid he hie hf m.continuous hm
  have h₂ := holder_semiconj he hje hie hd hid hg m.symm.continuous hinv
  obtain ⟨θ, ⟨hθ, hθ', _⟩, ⟨A, hA, ha⟩, B, hB, hb⟩ :=
    ((small_exponents one_pos).and (h₁.and h₂)).exists
  refine ⟨⟨κ, hz, hc, hc', θ, hθ, hθ', ?_, ?_⟩, rfl⟩
  · refine hp.lift_holder (κ := fun x ↦ κ x) hq hc hθ hA (fun x u v ↦ ?_)
    simpa only [hk, dist_eq_norm, comp_apply] using ha (q x u) (q x v)
  · refine hq.lift_holder (κ := fun x ↦ (κ x).symm) hp hc' hθ hB (fun x u v ↦ ?_)
    have hx (w : J) : m.symm (p x w) = q x ((κ x).symm w) := by
      apply m.injective
      rw [m.apply_symm_apply, hk, Homeomorph.apply_symm_apply]
    simpa only [hx, dist_eq_norm, comp_apply] using hb (p x u) (p x v)

end SmoothDynamics.RankOne.Coarse
