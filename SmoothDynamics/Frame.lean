/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.BallVolume
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Borel frames on compact Riemannian manifolds

A finite cover by compact patches inside bundle trivializations yields a Borel
choice with bounded condition number. The coefficient operator of the derivative
is continuous on each fixed pair of patches, so the chosen coordinates are
measurable and bounded, including at switches between patches.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace SmoothDynamics.Frame

theorem selector {X : Type*} [MeasurableSpace X] (s : Finset X) (U : X → Set X)
    (hm : ∀ i, MeasurableSet (U i)) :
    ∃ p : X → X, Measurable p ∧ ∀ x, x ∈ ⋃ i ∈ s, U i → p x ∈ s ∧ x ∈ U (p x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, measurable_id, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨p, hp, h⟩ := ih
    refine ⟨(U a).piecewise (fun _ => a) p, Measurable.piecewise (hm a) measurable_const hp, ?_⟩
    intro x hx
    by_cases hxa : x ∈ U a
    · simp [hxa]
    · have hxs : x ∈ ⋃ i ∈ s, U i := by simpa [hxa] using hx
      obtain ⟨h1, h2⟩ := h x hxs
      simp [hxa, h1, h2]

private theorem onPieces {X Y ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup Y] [MeasurableSpace Y] [BorelSpace Y]
    [Finite ι] (p : ι → Set X) (K : ι → Set X) (hm : ∀ i, MeasurableSet (p i))
    (hc : ∀ i, IsCompact (K i)) (hs : ∀ i, p i ⊆ K i) (hv : ∀ x, ∃ i, x ∈ p i)
    (g : ι → X → Y) (hg : ∀ i, ContinuousOn (g i) (K i)) (f : X → Y)
    (he : ∀ i, EqOn f (g i) (p i)) :
    Measurable f ∧ ∃ C : ℝ, 0 < C ∧ ∀ x, ‖f x‖ ≤ C := by
  classical
  constructor
  · intro s h
    let F := fun i => (p i).piecewise (g i) (fun _ => 0)
    have hF (i : ι) : Measurable (F i) :=
      ((hg i).mono (hs i)).measurable_piecewise continuousOn_const (hm i)
    have hx : f ⁻¹' s = ⋃ i, p i ∩ F i ⁻¹' s := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_preimage]
      constructor
      · intro hf
        obtain ⟨i, hi⟩ := hv x
        exact ⟨i, hi, by simpa only [F, piecewise_eq_of_mem _ _ _ hi, he i hi] using hf⟩
      · rintro ⟨i, hi, hf⟩
        rwa [he i hi, ← piecewise_eq_of_mem (p i) (g i) (fun _ => 0) hi]
    rw [hx]
    exact .iUnion fun i => (hm i).inter (h.preimage (hF i))
  · obtain ⟨C, hC⟩ :=
      (isCompact_iUnion (fun i => (hc i).image_of_continuousOn (hg i))).bddAbove_image
        (continuous_norm.continuousOn)
    refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x => ?_⟩
    obtain ⟨i, hi⟩ := hv x
    apply le_trans _ (le_max_right _ C)
    apply hC
    exact mem_image_of_mem _ (mem_iUnion.mpr ⟨i, x, hs i hi, (he i hi).symm⟩)

open Bundle Manifold

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "T(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d n : ℕ} {M N : Type*}
    [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace E(d) M] [IsManifold I(d) 1 M]
    [RiemannianBundle T(d,M)]
    [TopologicalSpace N] [MeasurableSpace N] [ChartedSpace E(n) N] [IsManifold I(n) 1 N]
    [RiemannianBundle T(n,N)]

/-- A finite selection of local tangent trivializations with compact domains.
The selector makes a Borel choice, and the frame need not be continuous. -/
structure Choice (d : ℕ) (M : Type*) [TopologicalSpace M] [MeasurableSpace M]
    [ChartedSpace E(d) M] [IsManifold I(d) 1 M] [RiemannianBundle T(d,M)] where
  s : Finset M
  K : M → Set M
  cls : ∀ i, IsClosed (K i)
  pick : M → M
  meas : Measurable pick
  sel : ∀ x, pick x ∈ s
  hit : ∀ x, x ∈ K (pick x)
  fits : ∀ i, K i ⊆ (trivializationAt E(d) T(d,M) i).baseSet
  bounded : ∃ C : ℝ, 0 < C ∧ ∀ x,
    ‖(trivializationAt E(d) T(d,M) (pick x)).continuousLinearMapAt ℝ x‖ ≤ C ∧
    ‖(trivializationAt E(d) T(d,M) (pick x)).symmL ℝ x‖ ≤ C

/-- The frame at a point, in the direction from the fiber to the model. -/
def Choice.e (a : Choice d M) (x : M) : TangentSpace I(d) x ≃L[ℝ] E(d) :=
  (trivializationAt E(d) T(d,M) (a.pick x)).continuousLinearEquivAt ℝ x
    (a.fits _ (a.hit x))

theorem Choice.bound (a : Choice d M) : ∃ C : ℝ, 0 < C ∧ ∀ x,
    ‖(a.e x).toContinuousLinearMap‖ ≤ C ∧ ‖(a.e x).symm.toContinuousLinearMap‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := a.bounded
  refine ⟨C, hC, fun x => ?_⟩
  unfold e
  rw [Trivialization.coe_continuousLinearEquivAt_eq',
    Trivialization.symm_continuousLinearEquivAt_eq']
  exact hb x

/-- Compactness and continuity of the metric give one bound for all chosen frames. -/
def choose (d : ℕ) (M : Type*) [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace E(d) M]
    [IsManifold I(d) 1 M] [RiemannianBundle T(d,M)]
    [IsContinuousRiemannianBundle E(d) T(d,M)]
    [T2Space M] [CompactSpace M] [BorelSpace M] : Choice d M := by
  classical
  let t := trivializationAt E(d) T(d,M)
  have loc (i : M) : ∃ K ∈ 𝓝 i, IsClosed K ∧ K ⊆ (t i).baseSet ∧ ∃ C : ℝ,
      ∀ x ∈ K, ‖(t i).continuousLinearMapAt ℝ x‖ ≤ C ∧ ‖(t i).symmL ℝ x‖ ≤ C := by
    obtain ⟨L, _, hL⟩ := eventually_norm_trivializationAt_lt E(d) T(d,M) i
    obtain ⟨D, _, hD⟩ := eventually_norm_symmL_trivializationAt_lt E(d) T(d,M) i
    have hb : (t i).baseSet ∈ 𝓝 i :=
      (t i).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' i)
    obtain ⟨K, hK, hKc, hKs⟩ := exists_mem_nhds_isClosed_subset (inter_mem hb (inter_mem hL hD))
    refine ⟨K, hK, hKc, fun x hx => (hKs hx).1, max L D, fun x hx => ?_⟩
    exact ⟨le_trans (le_of_lt (hKs hx).2.1) (le_max_left _ _),
      le_trans (le_of_lt (hKs hx).2.2) (le_max_right _ _)⟩
  let K := fun i => (loc i).choose
  have hK (i : M) : K i ∈ 𝓝 i := (loc i).choose_spec.1
  have cls (i : M) : IsClosed (K i) := (loc i).choose_spec.2.1
  have fits (i : M) : K i ⊆ (t i).baseSet := (loc i).choose_spec.2.2.1
  let C := fun i => (loc i).choose_spec.2.2.2.choose
  have hb (i : M) (x : M) (hx : x ∈ K i) :
      ‖(t i).continuousLinearMapAt ℝ x‖ ≤ C i ∧ ‖(t i).symmL ℝ x‖ ≤ C i :=
    (loc i).choose_spec.2.2.2.choose_spec x hx
  have cov : univ ⊆ ⋃ i, interior (K i) :=
    fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hK x)⟩
  let s := (isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_interior) cov).choose
  have cover : univ ⊆ ⋃ i ∈ s, interior (K i) :=
    (isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_interior) cov).choose_spec
  let pick := (selector s (fun i => interior (K i)) (fun _ => isOpen_interior.measurableSet)).choose
  have hp : Measurable pick :=
    (selector s (fun i => interior (K i)) (fun _ => isOpen_interior.measurableSet)).choose_spec.1
  have hsel (x : M) : pick x ∈ s ∧ x ∈ interior (K (pick x)) :=
    (selector s (fun i => interior (K i)) (fun _ => isOpen_interior.measurableSet)).choose_spec.2
      x (cover (mem_univ _))
  have hit (x : M) : x ∈ K (pick x) := interior_subset (hsel x).2
  refine ⟨s, K, cls, pick, hp, fun x => (hsel x).1, hit, fits, ?_⟩
  obtain ⟨B, hB⟩ := (s.finite_toSet.image C).bddAbove
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x => ?_⟩
  have hx : C (pick x) ≤ max 1 B :=
    le_trans (hB (mem_image_of_mem _ (hsel x).1)) (le_max_right _ _)
  exact ⟨(hb _ x (hit x)).1.trans hx, (hb _ x (hit x)).2.trans hx⟩

/-- Coefficient operator of the derivative, with source and target frames. -/
def mat (a : Choice d M) (b : Choice n N) (f : M → N) (x : M) : E(d) →L[ℝ] E(n) :=
  (b.e (f x)).toContinuousLinearMap.comp
    ((mfderiv I(d) I(n) f x).comp (a.e x).symm.toContinuousLinearMap)

private def localMat (i : M) (j : N) (f : M → N) (x : M) : E(d) →L[ℝ] E(n) :=
  ((trivializationAt E(n) T(n,N) j).continuousLinearMapAt ℝ (f x)).comp
    ((mfderiv I(d) I(n) f x).comp ((trivializationAt E(d) T(d,M) i).symmL ℝ x))

omit [MeasurableSpace M] [RiemannianBundle T(d,M)] [MeasurableSpace N] [RiemannianBundle T(n,N)] in
private theorem continuous_localMat (i : M) (j : N) {f : M → N}
    (hf : ContMDiff I(d) I(n) 1 f) (K : Set M)
    (hi : ∀ x ∈ K, x ∈ (trivializationAt E(d) T(d,M) i).baseSet)
    (hj : ∀ x ∈ K, f x ∈ (trivializationAt E(n) T(n,N) j).baseSet) :
    ContinuousOn (localMat (d := d) (n := n) i j f) K := by
  let a := trivializationAt E(d) T(d,M) i
  let b := trivializationAt E(n) T(n,N) j
  apply continuousOn_clm_apply.mpr
  intro v
  let S := fun x : M => TotalSpace.mk' E(d) x (a.symmL ℝ x v)
  have hs : ContinuousOn S K := by
    apply (a.continuousOn_symm_prodMk_left (v := v) |>.mono (show K ⊆ a.baseSet from hi)).congr
    intro x hx
    unfold S
    rw [a.symmL_apply (hi x hx)]
    exact a.mk_symm (hi x hx) _
  have ht := (hf.continuous_tangentMap le_rfl).comp_continuousOn hs
  have h : MapsTo ((tangentMap I(d) I(n) f) ∘ S) K b.source :=
    fun x hx => b.mem_source.mpr (hj x hx)
  apply (b.continuousOn.comp ht h).snd.congr
  intro x hx
  exact b.continuousLinearMapAt_apply_of_mem ℝ (hj x hx) _

/-- The derivative of every C¹ map between compact manifolds has bounded
measurable coefficients. This applies separately to a diffeomorphism and its inverse. -/
theorem mat_spec [T2Space M] [T2Space N] [BorelSpace M] [BorelSpace N] [CompactSpace M]
    (a : Choice d M) (b : Choice n N) {f : M → N} (hf : ContMDiff I(d) I(n) 1 f) :
    Measurable (mat a b f) ∧ ∃ C : ℝ, 0 < C ∧ ∀ x, ‖mat a b f x‖ ≤ C := by
  classical
  let p := fun ij : (↥a.s × ↥b.s) => {x | a.pick x = ij.1.val} ∩
    {x | b.pick (f x) = ij.2.val}
  let K := fun ij : (↥a.s × ↥b.s) => a.K ij.1 ∩ f ⁻¹' b.K ij.2
  let g := fun ij : (↥a.s × ↥b.s) => localMat (d := d) (n := n) ij.1.val ij.2.val f
  refine onPieces p K ?_ ?_ ?_ ?_ g ?_ _ ?_
  · intro ij
    exact ((measurableSet_singleton _).preimage a.meas).inter
      ((measurableSet_singleton _).preimage (b.meas.comp hf.continuous.measurable))
  · intro ij
    exact (a.cls _).isCompact.inter_right ((b.cls _).preimage hf.continuous)
  · intro ij x hx
    have h1 : a.pick x = ij.1.val := hx.1
    have h2 : b.pick (f x) = ij.2.val := hx.2
    exact ⟨h1 ▸ a.hit x, show f x ∈ b.K ij.2.val from h2 ▸ b.hit (f x)⟩
  · intro x
    exact ⟨(⟨a.pick x, a.sel x⟩, ⟨b.pick (f x), b.sel (f x)⟩), rfl, rfl⟩
  · intro ij
    exact continuous_localMat _ _ hf _ (fun _ hx => a.fits _ hx.1) (fun _ hx => b.fits _ hx.2)
  · intro ij x hx
    have h1 : a.pick x = ij.1.val := hx.1
    have h2 : b.pick (f x) = ij.2.val := hx.2
    unfold g
    rw [← h1, ← h2]
    unfold mat Choice.e localMat
    rw [Trivialization.coe_continuousLinearEquivAt_eq',
      Trivialization.symm_continuousLinearEquivAt_eq']

end SmoothDynamics.Frame
