/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Blocks
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Continuous projections from local frames

A frame identifies a finite product with a fiber. Its columns need
only be continuous at the chosen base point, where the frame must be
invertible. Invertibility persists nearby, so the action of the
projections on the columns determines their full coordinate matrices.
-/

@[expose] public section

open Filter Bundle ContinuousLinearMap
open scoped Topology

namespace SmoothDynamics.RankOne

section TotalFrames

variable {ι : Type*} [Finite ι] [DecidableEq ι] (J : ι → Type*)
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]
    {M : Type*} [TopologicalSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Projection onto a single factor of a finite product, as an endomorphism. -/
noncomputable def frameBlock (i : ι) : (∀ j, J j) →L[ℝ] (∀ j, J j) :=
  (ContinuousLinearMap.single ℝ J i).comp (ContinuousLinearMap.proj i)

/-- A projection is determined by how it acts on the individual frame columns. -/
theorem projection_eq_frame_conjugate (L : (∀ i, J i) ≃L[ℝ] F) (P : F →L[ℝ] F) (i : ι)
    (hp : ∀ j (v : J j), P (L (Pi.single j v)) =
      if i = j then L (Pi.single j v) else 0) :
    P = L.toContinuousLinearMap.comp ((frameBlock J i).comp L.symm.toContinuousLinearMap) := by
  let := Fintype.ofFinite ι
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := L.surjective y
  change P (L x) = L (Pi.single i (L.symm (L x) i))
  rw [L.symm_apply_apply]
  calc
    P (L x) = P (L (∑ j, Pi.single j (x j))) := by rw [Finset.univ_sum_single]
    _ = ∑ j, P (L (Pi.single j (x j))) := by rw [map_sum, map_sum]
    _ = L (Pi.single i (x i)) := by simp only [hp, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable [∀ i, CompleteSpace (J i)]

/-- Near an invertible center, the forward frame determines a continuous
conjugating family. No inverse or continuity away from the center is assumed. -/
theorem continuousAt_projection_of_frame {a : M} (L : M → (∀ i, J i) →L[ℝ] F)
    (hL : ContinuousAt L a) (ha : (L a).IsInvertible) (P : M → F →L[ℝ] F) (i : ι)
    (hp : ∀ᶠ x in 𝓝 a, ∀ j (v : J j), P x (L x (Pi.single j v)) =
      if i = j then L x (Pi.single j v) else 0) :
    ContinuousAt P a := by
  let := Fintype.ofFinite ι
  have hi : ContinuousAt ContinuousLinearMap.inverse (L a) := by
    obtain ⟨e, he⟩ := ha
    rw [← he]
    exact (contDiffAt_map_inverse (n := 0) e).continuousAt
  have hB : ContinuousAt (fun _ : M ↦ frameBlock J i) a := continuousAt_const
  refine (hL.clm_comp (hB.clm_comp (hi.comp hL))).congr_of_eventuallyEq ?_
  filter_upwards [hL.tendsto.eventually ha.eventually_nhds, hp] with x hx hpx
  obtain ⟨e, he⟩ := hx
  simp only [Function.comp_apply, ← he, inverse_equiv]
  exact projection_eq_frame_conjugate J e (P x) i (by rwa [← he] at hpx)

section Bundle

variable {E : M → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Coordinates relative to the trivialization centered at a point.
Only the frame at the chosen center has to be an isomorphism. -/
theorem continuousField_of_coordinate_frames (P : ι → ∀ x, E x →L[ℝ] E x)
    (h : ∀ a, ∃ L : M → (∀ i, J i) →L[ℝ] F, ContinuousAt L a ∧ (L a).IsInvertible ∧
      ∀ᶠ x in 𝓝 a, ∀ i j (v : J j),
        inCoordinates F E F E a x a x (P i x) (L x (Pi.single j v)) =
          if i = j then L x (Pi.single j v) else 0) :
    ∀ i, ContinuousField F (P i) := by
  intro i a
  obtain ⟨L, hL, ha, hp⟩ := h a
  exact continuousAt_projection_of_frame J L hL ha _ i (hp.mono fun _ hx ↦ hx i)

/-- An equivalent convenient test with a family of linear equivalences
in each local trivialization. Only the forward direction needs a bound. -/
theorem continuousField_of_local_frames (P : ι → ∀ x, E x →L[ℝ] E x)
    (h : ∀ a, ∃ L : M → (∀ i, J i) ≃L[ℝ] F,
      ContinuousAt (fun x ↦ (L x).toContinuousLinearMap) a ∧
      ∀ᶠ x in 𝓝 a, ∀ i j (v : J j),
        inCoordinates F E F E a x a x (P i x) (L x (Pi.single j v)) =
          if i = j then L x (Pi.single j v) else 0) :
    ∀ i, ContinuousField F (P i) := by
  apply continuousField_of_coordinate_frames J F P
  intro a
  obtain ⟨L, hL, hp⟩ := h a
  exact ⟨fun x ↦ (L x).toContinuousLinearMap, hL, ⟨L a, rfl⟩, hp⟩

/-- A local frame may be specified in the fibers themselves. Its
projection identities can then be checked before trivializing the bundle. -/
theorem continuousField_of_fiber_frames (P : ι → ∀ x, E x →L[ℝ] E x)
    (h : ∀ a, ∃ L : ∀ x, (∀ i, J i) →L[ℝ] E x,
      ContinuousAt (fun x ↦ ((trivializationAt F E a).continuousLinearMapAt ℝ x).comp (L x)) a ∧
      (L a).IsInvertible ∧
      ∀ᶠ x in 𝓝 a, ∀ i j (v : J j), P i x (L x (Pi.single j v)) =
        if i = j then L x (Pi.single j v) else 0) :
    ∀ i, ContinuousField F (P i) := by
  apply continuousField_of_coordinate_frames J F P
  intro a
  let e := trivializationAt F E a
  have ha : a ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  obtain ⟨L, hL, hi, hp⟩ := h a
  refine ⟨fun x ↦ (e.continuousLinearMapAt ℝ x).comp (L x), hL, ?_, ?_⟩
  · have he : (e.continuousLinearMapAt ℝ a).IsInvertible := by
      refine ⟨e.continuousLinearEquivAt ℝ a ha, ?_⟩
      apply ContinuousLinearMap.ext
      intro v
      exact congrFun (e.coe_continuousLinearEquivAt_eq ha) v
    exact he.comp hi
  · filter_upwards [e.open_baseSet.mem_nhds ha, hp] with x hx hpx
    intro i j v
    change e.continuousLinearMapAt ℝ x
      (P i x (e.symmL ℝ x (e.continuousLinearMapAt ℝ x (L x (Pi.single j v))))) = _
    rw [e.symmL_continuousLinearMapAt hx, hpx i j v]
    split <;> simp

end Bundle

end TotalFrames

section Summands

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (J : ι → Type*)
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Assemble maps on the separate factors into a map on their direct sum. -/
noncomputable def assembleFrame (L : ∀ i, J i →L[ℝ] V) : (∀ j, J j) →L[ℝ] V :=
  ∑ i, (L i).comp (ContinuousLinearMap.proj i)

omit [DecidableEq ι] in
theorem assembleFrame_apply (L : ∀ i, J i →L[ℝ] V) (w : ∀ i, J i) :
    assembleFrame J L w = ∑ i, L i (w i) := by
  simp only [assembleFrame, sum_apply, comp_apply, proj_apply]

theorem assembleFrame_single (L : ∀ i, J i →L[ℝ] V) (j : ι) (v : J j) :
    assembleFrame J L (Pi.single j v) = L j v := by
  rw [assembleFrame_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _), Pi.single_eq_same]
  exact fun i _ hij ↦ by rw [Pi.single_eq_of_ne hij, map_zero]

/-- Independence follows by testing a relation against each projection.
No uniform bound on the projections enters this argument. -/
theorem assembleFrame_injective (L : ∀ i, J i →L[ℝ] V)
    (hinj : ∀ i, Function.Injective (L i)) (P : ι → V →L[ℝ] V)
    (hp : ∀ i j (v : J j), P i (L j v) = if i = j then L j v else 0) :
    Function.Injective (assembleFrame J L) := by
  have he (i : ι) (x : ∀ j, J j) : P i (assembleFrame J L x) = L i (x i) := by
    simp only [assembleFrame_apply, map_sum, hp, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  intro x y h
  funext i
  apply hinj i
  rw [← he, ← he, h]

variable {M : Type*} [TopologicalSpace M] {E : M → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

omit [DecidableEq ι] in
/-- Continuity of each column in bundle coordinates gives continuity
of the whole change of frame in the operator norm. -/
theorem continuousAt_assembleFrame {a : M} (L : ∀ i x, J i →L[ℝ] E x)
    (hL : ∀ i, ContinuousAt (fun x ↦
      ((trivializationAt F E a).continuousLinearMapAt ℝ x).comp (L i x)) a) :
    ContinuousAt (fun x ↦ ((trivializationAt F E a).continuousLinearMapAt ℝ x).comp
      (assembleFrame J fun i ↦ L i x)) a := by
  let T := fun x ↦ (trivializationAt F E a).continuousLinearMapAt ℝ x
  let G := fun (i : ι) (x : M) ↦ ((T x).comp (L i x)).comp
    (ContinuousLinearMap.proj i : (∀ j, J j) →L[ℝ] J i)
  have he (x : M) : (T x).comp (assembleFrame J fun i ↦ L i x) = ∑ i, G i x := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [G, sum_apply, comp_apply, assembleFrame_apply, map_sum, proj_apply]
  change ContinuousAt (fun x ↦ (T x).comp (assembleFrame J fun i ↦ L i x)) a
  simp_rw [he]
  exact tendsto_finsetSum Finset.univ fun i _ ↦ (hL i).clm_comp continuousAt_const

/-- Local frames for the individual summands suffice. Injectivity of each
column and spanning of the fiber are needed only at the center. -/
theorem continuousField_of_summand_frames [∀ i, CompleteSpace (J i)] [∀ x, CompleteSpace (E x)]
    (P : ι → ∀ x, E x →L[ℝ] E x)
    (h : ∀ a, ∃ L : ∀ i x, J i →L[ℝ] E x,
      (∀ i, ContinuousAt (fun x ↦
        ((trivializationAt F E a).continuousLinearMapAt ℝ x).comp (L i x)) a) ∧
      (∀ i, Function.Injective (L i a)) ∧
      (∀ v : E a, ∃ w : ∀ i, J i, ∑ i, L i a (w i) = v) ∧
      ∀ᶠ x in 𝓝 a, ∀ i j (v : J j), P i x (L j x v) = if i = j then L j x v else 0) :
    ∀ i, ContinuousField F (P i) := by
  apply continuousField_of_fiber_frames J F P
  intro a
  obtain ⟨L, hL, hinj, hspan, hp⟩ := h a
  let W := fun x ↦ assembleFrame J fun i ↦ L i x
  refine ⟨W, continuousAt_assembleFrame J F L hL, ?_, ?_⟩
  · have hi : Function.Injective (W a) :=
      assembleFrame_injective J _ hinj (fun i ↦ P i a) hp.self_of_nhds
    have hs : Function.Surjective (W a) := by
      intro v
      obtain ⟨w, hw⟩ := hspan v
      exact ⟨w, (assembleFrame_apply _ _ _).trans hw⟩
    exact ⟨ContinuousLinearEquiv.ofBijective (W a) (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr hs), rfl⟩
  · filter_upwards [hp] with x hx
    intro i j v
    simp only [W, assembleFrame_single]
    exact hx i j v

end Summands

end SmoothDynamics.RankOne
