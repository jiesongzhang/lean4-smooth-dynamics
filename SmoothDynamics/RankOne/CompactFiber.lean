/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.BlockModel

/-!
# Compact families of maps in adapted coordinates

A first derivative test at one parameter gives uniform bounds on
the split equations in a product neighborhood. This applies to
infinite-dimensional parameter spaces as well.
-/

@[expose] public section

open Metric Set Filter Function Topology

namespace SmoothDynamics.RankOne

variable {X T W : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace T]
    [NormedAddCommGroup W]

/-- Uniformize an open condition along the compact central fiber. -/
theorem compact_fiber_eventually {P : X → T → Prop} {a : T}
    (h : ∀ x, ∀ᶠ z in 𝓝 (x, a), P z.1 z.2) :
    ∀ᶠ t in 𝓝 a, ∀ x, P x t := by
  let U := {z : X × T | P z.1 z.2}
  have hU : (univ : Set X) ×ˢ {a} ⊆ interior U := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    change t = a at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (h x)
  obtain ⟨_, V, _, hV, hu, hv, ht⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton isOpen_interior hU
  filter_upwards [hV.mem_nhds (hv (mem_singleton a))] with t ht' x
  exact interior_subset (ht (show (x, t) ∈ _ from ⟨hu (mem_univ x), ht'⟩))

/-- A common chart radius and a common neighborhood of the parameter. -/
theorem compact_fiber_ball {P : X → T → W → Prop} {a : T}
    (h : ∀ x, ∀ᶠ z in 𝓝 (x, a, (0 : W)), P z.1 z.2.1 z.2.2) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝 a, ∀ x, ∀ w ∈ closedBall 0 R, P x t w := by
  have hu := compact_fiber_eventually (P := fun x t ↦ P x t.1 t.2) (a := (a, (0 : W))) h
  rw [nhds_prod_eq] at hu
  obtain ⟨U, hU, B, hB, hsub⟩ := Filter.mem_prod_iff.mp hu
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [hU] with t ht x w hw
  have hw' := hb (closedBall_subset_ball (half_lt_self hr) hw)
  exact hsub (show (t, w) ∈ U ×ˢ B from ⟨ht, hw'⟩) x

end SmoothDynamics.RankOne
