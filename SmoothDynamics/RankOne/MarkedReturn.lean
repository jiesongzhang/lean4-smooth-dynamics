/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.NeutralMarking
public import SmoothDynamics.RankOne.UniformComposition

/-!
# Change of origin on the model neutral group

The marked generator goes from one plaque center to another. Composing
with the change of origin removes that shift of centers. This argument
does not use smoothness of the markings.
-/

@[expose] public section

open Filter Function Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι C D V E : Type*}
  [TopologicalSpace ι] [Group C] [TopologicalSpace C] [Group D]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E]

open Set

namespace NeutralMarking

variable (P : NeutralMarking ι C E) (M : NeutralModel C D V) (σ : ι → ι)

/-- The marked generator in the charts at the initial and final centers. -/
def generator (i : ι) (x : E) : E := P.mark (σ i) (M.map (P.read i x))

/-- Change from the final center back to the initial one, keeping the
neutral group coordinate. -/
def changeOrigin (i : ι) (x : E) : E := P.mark i (P.read (σ i) x)

theorem generator_zero (i) : P.generator M σ i 0 = 0 := by
  simp only [generator, P.read_zero, map_one, P.center]

variable [CompactSpace ι]

/-- A joint neighborhood at each marked origin gives a common
neighborhood of the identity in the model group. -/
theorem uniform_at_one {Q : ι → C → Prop}
    (h : ∀ i, ∀ᶠ p : ι × C in 𝓝 (i, 1), Q p.1 p.2) :
    ∀ᶠ c in 𝓝 (1 : C), ∀ i, Q i c := by
  let U := {p : ι × C | Q p.1 p.2}
  have hU : (univ : Set ι) ×ˢ {(1 : C)} ⊆ interior U := by
    rintro ⟨i, c⟩ ⟨_, hc⟩
    change c = 1 at hc
    subst c
    exact mem_interior_iff_mem_nhds.mpr (h i)
  obtain ⟨_, W, _, hW, hu, hw, ht⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton isOpen_interior hU
  filter_upwards [hW.mem_nhds (hw (mem_singleton 1))] with c hc
  exact fun i ↦ interior_subset (ht (show (i, c) ∈ _ from ⟨hu (mem_univ i), hc⟩))

/-- The inverse identity holds on a fixed group neighborhood, so even
a discontinuous choice of target plaque charts is allowed. -/
theorem read_mark_uniform :
    ∀ᶠ c in 𝓝 (1 : C), ∀ i, P.read i (P.mark i c) = c :=
  uniform_at_one P.read_mark

/-- The formula for the return in Section 6.1. -/
theorem return_formula : UniformNear (fun i x ↦
    P.changeOrigin σ i (P.generator M σ i x) = P.returns M i x) := by
  refine UniformNear.of_compact (fun i ↦ ?_)
  have h : Tendsto M.map (𝓝 1) (𝓝 1) := by simpa using M.map_cont.tendsto 1
  filter_upwards [(h.comp (P.read_tendsto i)).eventually P.read_mark_uniform] with p hp
  exact congrArg (P.mark p.1) (hp (σ p.1))

/-- Only the generator and the transport between the two centers need
uniform smoothness here. -/
theorem return_smooth [NormedSpace ℝ E]
    (hg : UniformlySmooth (P.generator M σ)) (hc : UniformlySmooth (P.changeOrigin σ)) :
    UniformlySmooth (P.returns M) :=
  (hc.comp hg (P.generator_zero M σ)).congr (P.return_formula M σ)

end NeutralMarking

end SmoothDynamics.RankOne
