/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.PlaqueInvariance
public import SmoothDynamics.RankOne.MarkedModel

/-!
# A geometric criterion for the Anosov elements

This is the last implication of Section 2, after the construction of
the coarse plaques. Its inputs are plaque parametrizations, local
frames, a fixed commuting contraction for each block and the marked
model coordinates. The tangent projections, equivariance in both
time directions, and uniform exponential bounds are conclusions.

The criterion is conditional on these geometric data. In particular
it does not carry out the induction on the slope intervals.
-/

@[expose] public section

open Bundle Function Filter Set Topology Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E H M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ι : Type*} [Fintype ι] {J : ι → Type*}
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]
    {p : ∀ i, M → J i → M} {e : M → W}

/-- The tangent columns in the chosen parametrizations. -/
noncomputable def plaqueColumns (hp : ∀ i, RegularPlaques I (p i) W)
    (i : ι) (x : M) : J i →L[ℝ] TangentSpace I x :=
  centerTangent I (p i x) ((hp i).center x)

variable [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Smooth plaques with uniformly transverse tangents which admit
continuous local frames. No global triviality is assumed. -/
structure PlaqueAtlas (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (e : M → W) (p : ∀ i, M → J i → M) : Prop where
  observe : ContMDiff I 𝓘(ℝ, W) ∞ e
  immersion : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x)
  regular : ∀ i, RegularPlaques I (p i) W
  transverse : TransverseFrame (E := fun x : M ↦ TangentSpace I x) (plaqueColumns regular)
  frames : ∀ a, ∃ L : ∀ i x, J i →L[ℝ] TangentSpace I x,
    (∀ i, ContinuousAt (fun x ↦
      ((trivializationAt E (fun y : M ↦ TangentSpace I y) a).continuousLinearMapAt ℝ x).comp
        (L i x)) a) ∧
    (∀ i, L i a = plaqueColumns regular i a) ∧
    ∀ᶠ x in 𝓝 a, ∀ i (v : J i), ∃ w, L i x v = plaqueColumns regular i x w

variable [∀ i, CompleteSpace (J i)] [∀ x : M, CompleteSpace (TangentSpace I x)]
    {g : M ≃ₘ⟮I, I⟯ M}

/-- The invariant continuous projections are constructed from the
plaques. It suffices that the forward map preserve plaque germs. -/
theorem PlaqueAtlas.splitting (A : PlaqueAtlas I e p)
    (h : ∀ i, PreservesPlaques g (p i)) :
    CoarseSplitting I g A.transverse.projection := by
  have hstep (i : ι) (x : M) (v : TangentSpace I x) :
      mfderiv I I g x (A.transverse.projection i x v) =
        A.transverse.projection i (g x) (mfderiv I I g x v) :=
    A.transverse.natural (mfderiv I I g x)
      (fun j ↦ (A.regular j).invariant A.observe A.immersion g.contMDiff (h j) x) i v
  exact ⟨A.transverse.continuous E A.frames, A.transverse.idempotent, A.transverse.annihilate,
    A.transverse.total, fun i ↦ intertwines_of_step g.contMDiff (hstep i),
    fun i ↦ intertwines_of_step g.symm.contMDiff (inverse_step (g := g) (hstep i))⟩


/-- Data on one contracting ray. The fixed contraction can be chosen
separately for each block and need not be the given regular element. -/
def ContractingRay {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : M → M) (e : M → W)
    (q : M → U → M) (T : V →L[ℝ] V) : Prop :=
  gelfandRadius T < 1 ∧ Nonempty (ModelPlaque f e q T) ∧
    ∃ F : Equiv.Perm M, Function.Commute F f ∧ Nonempty (ShortContraction e q F)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]

theorem PlaqueAtlas.contraction (A : PlaqueAtlas I e p)
    {f : M → M} (hf : ContMDiff I I ∞ f) (i : ι) {T : V i →L[ℝ] V i}
    (h : ContractingRay f e (p i) T) :
    ContractsField f (tangentIterates I f) (A.transverse.projection i) := by
  obtain ⟨ht, ⟨hm⟩, F, hc, ⟨hs⟩⟩ := h
  exact (A.regular i).contracts A.observe A.immersion hf hc hs hm ht (A.transverse.lifting i)

/-- A regular element is Anosov once its signed model blocks admit
uniformly transverse plaque charts with the short contraction data. -/
theorem PlaqueAtlas.isAnosov (A : PlaqueAtlas I e p)
    (h : ∀ i, PreservesPlaques g (p i)) (χ : ι → ℝ) (hχ : ∀ i, χ i ≠ 0)
    (T : ∀ i, V i →L[ℝ] V i)
    (hs : ∀ i, χ i < 0 → ContractingRay g e (p i) (T i))
    (hu : ∀ i, 0 < χ i → ContractingRay g.symm e (p i) (T i)) :
    IsAnosov I g :=
  isAnosov_of_signed_contraction I (A.splitting h) χ hχ
    (fun i hi ↦ A.contraction (V := V) g.contMDiff i (hs i hi))
    (fun i hi ↦ A.contraction (V := V) g.symm.contMDiff i (hu i hi))

end SmoothDynamics.RankOne
