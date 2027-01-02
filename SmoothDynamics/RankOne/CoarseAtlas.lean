/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseAssembly
public import SmoothDynamics.RankOne.CoarseRegular

/-!
# An atlas of all slopes from an atlas of full plaques

At a reference point a, freeze the arbitrary choice of coordinates
on each slope at a. Project these fixed columns onto the moving
linear images in the full plaques. This gives local continuous frames
for all refined summands.
-/

@[expose] public section

open Filter Function Metric Set Topology
open Bundle Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ι : Type*} [Fintype ι] {J : ι → Type*}
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]
    {p : ∀ i, M → J i → M} {e : M → W}
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Full plaques with continuous center derivatives in their original
parameters. Usually the index set consists of stable and unstable. -/
structure FullPlaques (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (e : M → W) (p : ∀ i, M → J i → M) : Prop where
  observe : ContMDiff I 𝓘(ℝ, W) ∞ e
  immersion : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x)
  regular : ∀ i, RegularPlaques I (p i) W
  transverse : TransverseFrame (E := fun x : M ↦ TangentSpace I x) (plaqueColumns regular)
  columns : ∀ a i, ContinuousAt (fun x ↦
    ((trivializationAt E (fun y : M ↦ TangentSpace I y) a).continuousLinearMapAt ℝ x).comp
      (plaqueColumns regular i x)) a

/-- Index the slopes in each full summand separately. -/
abbrev Slopes (N : ι → ℕ) := Σ i, Fin (N i)

variable {N : ι → ℕ} {R U : ∀ i, ℕ → M → J i → J i}
    {Y : Slopes N → Type*} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]

/-- The actual manifold plaques in the new parameter spaces. -/
def refined (p : ∀ i, M → J i → M)
    (S : ∀ j : Slopes N, Slice (R j.1) j.2.val (U j.1 j.2.val) (Y j))
    (a : Slopes N → ℝ) (j : Slopes N) : M → Y j → M :=
  (S j).plaque (p j.1) (a j)

/-- Assembly of the new atlas. Its regularity, including bounds against
all ambient tests, is available for all small enough positive scales
by `Slice.regular_plaques`. -/
theorem FullPlaques.atlas [∀ i, FiniteDimensional ℝ (J i)] (A : FullPlaques I e p)
    (P : ∀ i, Splitting (R i) (N i) (U i))
    (S : ∀ j : Slopes N, Slice (R j.1) j.2.val (U j.1 j.2.val) (Y j))
    (a : Slopes N → ℝ) (ha : ∀ j, 0 < a j)
    (hr : ∀ j, RegularPlaques I (refined p S a j) W) :
    PlaqueAtlas I e (refined p S a) := by
  let B := plaqueColumns A.regular
  let C := fun (j : Slopes N) (x : M) ↦ a j • (S j).frame.column x
  have he (j : Slopes N) (x : M) :
      plaqueColumns hr j x = (B j.1 x).comp (C j x) := by
    ext z
    exact (S j).column (A.regular j.1) (hr j) A.observe A.immersion x z
  refine ⟨A.observe, A.immersion, hr, ?_, ?_⟩
  · have hC (i : ι) : TransverseFrame (E := fun _ : M ↦ J i)
        (J := fun k : Fin (N i) ↦ Y ⟨i, k⟩) (fun k x ↦ C ⟨i, k⟩ x) :=
      (P i).transverse (J := fun k : Fin (N i) ↦ Y ⟨i, k⟩)
        (fun k ↦ a ⟨i, k⟩) (fun k ↦ ha ⟨i, k⟩) (fun k ↦ (S ⟨i, k⟩).frame)
    rw [show plaqueColumns hr = fun j x ↦ (B j.1 x).comp (C j x) from
      funext fun j ↦ funext (he j)]
    exact assemble (C := C) A.transverse hC
  intro b
  let Q := fun (j : Slopes N) ↦ lin (U j.1 j.2.val)
  let L := fun (j : Slopes N) (x : M) ↦ (B j.1 x).comp ((Q j x).comp (C j b))
  refine ⟨L, fun j ↦ ?_, fun j ↦ ?_, Eventually.of_forall fun x j z ↦ ?_⟩
  · have hc : Continuous (Q j) := (P j.1).continuous j.2.val j.2.isLt
    exact (A.columns b j.1).clm_comp
      (hc.continuousAt.clm_comp (continuousAt_const (y := C j b)))
  · rw [he]
    ext z
    change B j.1 b (lin (U j.1 j.2.val) b (a j • (S j).frame.column b z)) = _
    rw [map_smul, (S j).frame.fixed]
    rfl
  · refine ⟨(S j).frame.row x ((S j).frame.column b z), ?_⟩
    rw [he]
    change B j.1 x (lin (U j.1 j.2.val) x (a j • (S j).frame.column b z)) =
      B j.1 x (a j • (S j).frame.column x ((S j).frame.row x ((S j).frame.column b z)))
    rw [map_smul, (S j).frame.project]


end SmoothDynamics.RankOne.Coarse
