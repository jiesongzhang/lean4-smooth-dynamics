/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.MarkedReturn
public import SmoothDynamics.RankOne.RecenterComparison
public import SmoothDynamics.RankOne.UniformImmersion

/-!
# Restricting an ambient generator to marked plaques

The plaque parametrizations have bounded derivatives, and the target
parametrizations are immersions at the origins. Read the restriction of
the ambient smooth map through these immersions to get the intrinsic
generator estimates. No smoothness of the markings is used.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι C D V W E F : Type*} [TopologicalSpace ι] [CompactSpace ι]
  [NormedAddCommGroup W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Ambient composition on the open domain of a smooth map, allowing
the centers of the inner family to vary. -/
theorem UniformlySmooth.postcompose [NormedSpace ℝ W] [FiniteDimensional ℝ E]
    {p : ι → W → E} (hp : UniformlySmooth p) (hc : Continuous (fun i ↦ p i 0))
    {g : E → F} {s : Set E} (ho : IsOpen s) (hs : ∀ i, p i 0 ∈ s) (hg : ContDiffOn ℝ ∞ g s) :
    UniformlySmooth (fun i ↦ g ∘ p i) := by
  have h := (uniform_translates hc hs ho hg).comp hp.increments (fun _ ↦ sub_self _)
  simpa only [comp_def, add_sub_cancel] using h

namespace NeutralMarking

variable [Group C] [TopologicalSpace C] [Group D] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (P : NeutralMarking ι C W) (M : NeutralModel C D V) (σ : ι → ι)

/-- The marked generator takes small plaques to small plaques uniformly,
independently of the choice of target charts. -/
theorem generator_small : UniformSmall (P.generator M σ) := by
  intro r hr
  have hm : ∀ᶠ c in 𝓝 (1 : C), ∀ j, P.mark j c ∈ ball 0 r :=
    uniform_at_one (Q := fun j c ↦ P.mark j c ∈ ball 0 r)
      (fun j ↦ (P.mark_tendsto j) (ball_mem_nhds _ hr))
  refine UniformNear.of_compact fun i ↦ ?_
  have h : Tendsto M.map (𝓝 1) (𝓝 1) := by simpa using M.map_cont.tendsto 1
  filter_upwards [(h.comp (P.read_tendsto i)).eventually hm] with p hp
  exact hp (σ p.1)

variable [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A smooth ambient generator has uniformly smooth plaque expressions.
The intertwining identity is only required in the common group parameter. -/
theorem generator_smooth {p : ι → W → E} {q : ι → W → F}
    (hp : UniformlySmooth p) (hc : Continuous (fun i ↦ p i 0))
    (hq : ContinuousPlaqueDerivatives q) (hi : ∀ i, Injective (fderiv ℝ (q i) 0))
    {g : E → F} {s : Set E} (ho : IsOpen s) (hs : ∀ i, p i 0 ∈ s) (hg : ContDiffOn ℝ ∞ g s)
    (ha : ∀ i, ∀ᶠ z : ι × C in 𝓝 (i, 1),
      q z.1 (P.mark (σ z.1) (M.map z.2)) = g (p z.1 (P.mark z.1 z.2))) :
    UniformlySmooth (P.generator M σ) := by
  refine UniformlySmooth.of_immersion ?_ (P.generator_small M σ) hq.smooth hq.differential hi
  refine (hp.postcompose hc ho hs hg).congr (UniformNear.of_compact fun i ↦ ?_)
  have ht := continuousAt_fst.tendsto.prodMk_nhds (P.read_tendsto i)
  filter_upwards [ht.eventually (ha i), P.mark_read i] with z hz he
  exact (congrArg (g ∘ p z.1) he.symm).trans hz.symm

end NeutralMarking

end SmoothDynamics.RankOne
