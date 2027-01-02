/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.FiberGap
public import SmoothDynamics.RankOne.NeutralTransport
public import SmoothDynamics.RankOne.OpenNeutralQuotient

/-!
# The reference box for the neutral subgroup

The action is the right translation action transported to the smooth
total space. The product box is only topological. Its first coordinate
absorbs the two nonzero signs and acts inside a fiber. Openness and the
local description of the fibers are proved on this model before any
smooth structure on the quotient is available.
-/

@[expose] public section

open Filter Function Manifold MeasureTheory MeasureTheory.Measure Module Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {G C X Y A : Type*} [Group G] [Group C] [TopologicalSpace C]
    [TopologicalSpace X] [TopologicalSpace A] {D P : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Local product coordinates and the smooth family of changes of origin
on the reference plaque. The model group is `G`, the kernel is `N`, and
`j` includes the neutral subgroup. -/
structure NeutralBox (R : RightTranslations G X) (N : Subgroup G) (j : C →* G)
    (x : X) (A : Type*) [TopologicalSpace A] (D : Type) [NormedAddCommGroup D]
    [NormedSpace ℝ D] where
  product : OpenPartialHomeomorph (A × C) X
  origin : A
  source : (origin, (1 : C)) ∈ product.source
  formula : ∀ᶠ b : A × C in 𝓝 (origin, 1), ∃ n ∈ N, product b = R.act (n * j b.2) x
  coord : OpenPartialHomeomorph C D
  identity : (1 : C) ∈ coord.source
  action : N.comap j → D → D
  regular : SmoothSlices action
  translation : ∀ᶠ b : N.comap j × D in 𝓝 (1, coord 1),
    action b.1 b.2 = coord ((b.1 : C) * coord.symm b.2)

namespace NeutralBox

variable {R : RightTranslations G X} {N : Subgroup G} {j : C →* G} {x : X}
    (B : NeutralBox R N j x A D) [TopologicalSpace Y] {q : X → Y}

/-- The group parameter corresponding to a smooth neutral coordinate. -/
def parameter (w : D) : G := j (B.coord.symm w)

include B in
/-- The full projection is open, and hence so is its restriction to the
reference plaque locally at every sufficiently short parameter. -/
theorem local_openness [N.Normal] (hq : IsQuotientMap q)
    (hc : ∀ g, Continuous (R.act g)) (hf : ∀ a b, q a = q b ↔ ∃ n ∈ N, R.act n a = b) :
    ∀ᶠ c in 𝓝 (1 : C), Filter.map (fun t ↦ q (R.act (j t) x)) (𝓝 c) =
      𝓝 (q (R.act (j c) x)) := by
  have ho : IsOpenMap q := by
    apply isOpenMap_of_fiber_actions hq (fun n : N ↦ R.act n) (fun n ↦ hc n)
    intro a b
    rw [hf]
    exact ⟨fun ⟨n, hn, he⟩ ↦ ⟨⟨n, hn⟩, he⟩, fun ⟨n, he⟩ ↦ ⟨n, n.property, he⟩⟩
  apply local_openness_of_product hq.continuous ho B.source
  filter_upwards [B.formula] with b hb
  obtain ⟨n, hn, he⟩ := hb
  rw [comp_apply, he, R.mul]
  exact RightTranslations.preservesFibers_of_normal hf
    ((hf x _).mpr ⟨n, hn, rfl⟩).symm (j b.2)

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [N.Normal] [IsTopologicalGroup C] [T2Space C] [T1Space Y]
    [MeasurableSpace (N.comap j)] [OpensMeasurableSpace (N.comap j)]
    [MeasurableMul (N.comap j)] [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

/-- The quotient coordinate over a reference plaque. The stabilizer
hypothesis holds in particular when the action is locally free and
the acting group is second countable. -/
theorem transverse_chart (hN : IsClosed (N : Set G)) (hj : Continuous j)
    (hq : IsQuotientMap q) (hc : ∀ g, Continuous (R.act g))
    (hx : Continuous (fun g ↦ R.act g x)) (hd : {g | R.act g x = x}.Countable)
    (hf : ∀ a b, q a = q b ↔ ∃ n ∈ N, R.act n a = b)
    (μ : Measure (N.comap j)) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant] (e : N.comap j ≃ₜ P) (he : e.symm 0 = 1)
    (hdiv : ContDiff ℝ ∞ (fun p : P × P ↦ e (e.symm p.1 * (e.symm p.2)⁻¹)))
    (hline : ∀ (v : P) (t s : ℝ), e.symm ((t + s) • v) = e.symm (t • v) * e.symm (s • v)) :
    ∃ a : TransverseChart D Y (finrank ℝ D - finrank ℝ P),
      q x ∈ a.chart.source ∧ a.chart (q x) = 0 ∧ a.center = B.coord 1 ∧
      (∀ w, a.projection w = q (R.act (B.parameter w) x)) ∧
      ∀ v ∈ a.chart.target, a.center + (v : D) ∈ B.coord.target ∧
        IsSubmersionAt 𝓘(ℝ, D) 𝓘(ℝ, a.slice) ∞ (a.chart ∘ a.projection)
          (a.center + (v : D)) := by
  have hclosed : IsClosed {g | q (R.act g x) = q x} :=
    isClosed_singleton.preimage (hq.continuous.comp hx)
  have hgap := RightTranslations.fiber_gap hN hf hclosed hd
  have hcos := (RightTranslations.preservesFibers_of_normal hf).local_cosets hj hgap
  obtain ⟨a, ha, hz, ha', hp, hs⟩ := transverse_chart_of_open μ e he hdiv hline B.coord
    B.identity B.action B.regular B.translation _ (B.local_openness hq hc hf) hcos
  simp only [map_one, R.one] at ha hz
  exact ⟨a, ha, hz, ha', congrFun hp, hs⟩

end NeutralBox

end SmoothDynamics.RankOne
