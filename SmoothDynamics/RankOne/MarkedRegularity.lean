/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.PlaqueGenerator
public import SmoothDynamics.RankOne.MarkedWall
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Quotient and action estimates from ambient charts

On the neutral plaque the quotient is an ambient smooth map composed
with a parametrization and centered at its value at the origin. The
submersion test is the rank of the restriction of its differential.
Joint continuity of action values follows directly from the marking.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι C D E Y : Type*} {V W : Type} [TopologicalSpace ι]
  [Group C] [TopologicalSpace C] [Group D]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

namespace NeutralMarking

variable (P : NeutralMarking ι C W) (M : NeutralModel C D V)

omit [NormedSpace ℝ W] in
/-- Continuity in the plaque center and both movement variables. -/
theorem moves_continuous [ContinuousMul C] (h : Continuous M.exp) (i : ι) :
    ∀ᶠ p in 𝓝 (i, 0), ContinuousAt (uncurry (P.moves M)) p := by
  have hv : Tendsto (fun p : ι × (V × W) ↦ M.exp p.2.1) (𝓝 (i, 0)) (𝓝 1) := by
    have ht := (h.comp (continuous_snd.fst :
      Continuous fun p : ι × (V × W) ↦ p.2.1)).tendsto (i, 0)
    simpa only [comp_def, Prod.fst_zero, M.exp_zero] using ht
  have hp : Tendsto (fun p : ι × (V × W) ↦ (p.1, p.2.2)) (𝓝 (i, 0)) (𝓝 (i, 0)) :=
    (continuous_fst.prodMk continuous_snd.snd).tendsto (i, 0)
  have hx := hv.mul ((P.read_tendsto i).comp hp)
  rw [one_mul] at hx
  have ht := continuousAt_fst.tendsto.prodMk_nhds hx
  filter_upwards [ht.eventually (P.mark_cont i), hp.eventually (P.read_cont i)] with p hm hr
  refine hm.comp (x := p)
    (f := fun z : ι × (V × W) ↦ (z.1, M.exp z.2.1 * P.read z.1 z.2.2)) ?_
  refine continuousAt_fst.prodMk ((h.continuousAt.comp (continuousAt_snd.fst)).mul ?_)
  exact hr.comp (x := p) (f := fun z : ι × (V × W) ↦ (z.1, z.2.2))
    (continuousAt_fst.prodMk (continuousAt_snd.snd))

variable [CompactSpace ι] [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]
  {p : ι → W → E} {y : ι → D → Y} {Q : E → Y} {s : Set E}

/-- Quotient estimates and the formula for its differential in the plaque
parameter. The comparison in group coordinates is used only as a local
identity, so the marking itself need not be smooth. -/
theorem projection_regular (hp : UniformlySmooth p)
    (hc : ∀ i, ∀ᶠ z in 𝓝 (i, 0), ContinuousAt (uncurry p) z)
    (ho : IsOpen s) (hs : ∀ i, p i 0 ∈ s) (hQ : ContDiffOn ℝ ∞ Q s)
    (ha : ∀ i, ∀ᶠ z : ι × C in 𝓝 (i, 1),
      y z.1 (M.quotient z.2) = Q (p z.1 (P.mark z.1 z.2)) - Q (p z.1 0)) :
    (∀ i, y i 1 = 0) ∧ ContinuousPlaqueDerivatives (P.projection M y) ∧
      ∀ i, fderiv ℝ (P.projection M y i) 0 =
        (fderiv ℝ Q (p i 0)).comp (fderiv ℝ (p i) 0) := by
  have h0 : Continuous (fun i ↦ p i 0) := by
    refine continuous_iff_continuousAt.mpr fun i ↦ ?_
    exact (hc i).self_of_nhds.comp (x := i) (f := fun j : ι ↦ (j, (0 : W)))
      (continuousAt_id.prodMk continuousAt_const)
  let f := fun i x ↦ Q (p i x) - Q (p i 0)
  have he (i) : uncurry f =ᶠ[𝓝 (i, 0)] uncurry (P.projection M y) := by
    have ht := continuousAt_fst.tendsto.prodMk_nhds (P.read_tendsto i)
    filter_upwards [ht.eventually (ha i), P.mark_read i] with z hz h
    exact (congrArg (fun u ↦ Q (p z.1 u) - Q (p z.1 0)) h.symm).trans hz.symm
  have he' : UniformNear (fun i x ↦ f i x = P.projection M y i x) :=
    UniformNear.of_compact he
  have hf : UniformlySmooth f := (hp.postcompose h0 ho hs hQ).increments
  refine ⟨fun i ↦ ?_, (hf.congr he').continuous_derivatives ?_, fun i ↦ ?_⟩
  · have h := he'.zero i
    simpa only [projection, read_zero, map_one, f, sub_self] using h.symm
  · intro i
    have ht := (hc i).self_of_nhds.tendsto
    have hw' : Continuous (fun z : ι × W ↦ Q (p z.1 0)) := by
      refine continuous_iff_continuousAt.mpr fun z ↦ ?_
      exact (hQ.contDiffAt (ho.mem_nhds (hs z.1))).continuousAt.comp
        (x := z) (f := fun p' ↦ p p'.1 0) ((h0.comp continuous_fst).continuousAt)
    filter_upwards [hc i, ht (ho.mem_nhds (hs i)),
      eventually_eventuallyEq_nhds.mpr (he i)] with z hz h h'
    have hd : ContinuousAt (uncurry f) z :=
      (((hQ.contDiffAt (ho.mem_nhds h)).continuousAt.comp hz).sub hw'.continuousAt)
    exact hd.congr_of_eventuallyEq h'.symm
  · have hd := (hQ.contDiffAt (ho.mem_nhds (hs i))).differentiableAt (by simp)
    have h := (hd.hasFDerivAt.comp 0
      ((hp.at_zero i).differentiableAt (by simp)).hasFDerivAt).sub_const (Q (p i 0))
    exact (h.congr_of_eventuallyEq (Filter.EventuallyEq.symm (he'.at_index i))).fderiv

end NeutralMarking

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ContinuousMul C] [CompactSpace ι] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- Obtain the regularity inputs for the relative wall from ambient maps.
Only the intrinsic transport and the action need separate estimates.
The rank condition is on the ambient quotient restricted to the plaque. -/
theorem MarkedPlaqueRegularity.of_ambient
    {P : NeutralMarking ι C W} {M : NeutralModel C D V} {y : ι → D → Y} {σ : ι → ι}
    (hd : Module.finrank ℝ W = Module.finrank ℝ Y + Module.finrank ℝ V)
    {p : ι → W → E} (hp : UniformlySmooth p)
    (hc : ∀ i, ∀ᶠ z in 𝓝 (i, 0), ContinuousAt (uncurry p) z)
    {r : ι → W → F} (hr : ContinuousPlaqueDerivatives r)
    (hi : ∀ i, Injective (fderiv ℝ (r i) 0))
    {g : E → F} {Q : E → Y} {s : Set E}
    (ho : IsOpen s) (hs : ∀ i, p i 0 ∈ s)
    (hg : ContDiffOn ℝ ∞ g s) (hQ : ContDiffOn ℝ ∞ Q s)
    (hq : ∀ i, Surjective ((fderiv ℝ Q (p i 0)).comp (fderiv ℝ (p i) 0)))
    (hproj : ∀ i, ∀ᶠ z : ι × C in 𝓝 (i, 1),
      y z.1 (M.quotient z.2) = Q (p z.1 (P.mark z.1 z.2)) - Q (p z.1 0))
    (hgen : ∀ i, ∀ᶠ z : ι × C in 𝓝 (i, 1),
      r z.1 (P.mark (σ z.1) (M.map z.2)) = g (p z.1 (P.mark z.1 z.2)))
    (ht : UniformlySmooth (P.changeOrigin σ))
    (hm : UniformlySmooth (P.moves M)) (he : Continuous M.exp) :
    MarkedPlaqueRegularity P M y σ := by
  obtain ⟨hz, hdQ, hder⟩ := P.projection_regular M hp hc ho hs hQ hproj
  have h0 : Continuous (fun i ↦ p i 0) := by
    refine continuous_iff_continuousAt.mpr fun i ↦ ?_
    exact (hc i).self_of_nhds.comp (x := i) (f := fun j : ι ↦ (j, (0 : W)))
      (continuousAt_id.prodMk continuousAt_const)
  exact ⟨hd, hz, hdQ, fun i ↦ (hder i).symm ▸ hq i,
    P.generator_smooth M σ hp h0 hr hi ho hs hg hgen, ht,
    hm.continuous_derivatives (P.moves_continuous M he)⟩

end SmoothDynamics.RankOne
