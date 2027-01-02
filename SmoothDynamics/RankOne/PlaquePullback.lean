/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.NeutralTransport
public import SmoothDynamics.RankOne.SpanningPlaques

/-!
# The plaque version of the quotient criterion

One may test the ambient pullback directly on parametrized plaques. A
constant plaque only needs the fiber identity. For a neutral plaque use
its comparison into a compact part of the reference chart.
-/

@[expose] public section

open Filter Function Manifold Set
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U W : Set E} {η : ℝ}

/-- The prescribed lifts and Hölder estimates persist on fewer centers. -/
theorem PlaquePatch.restrict {p : E → V → E} (hp : PlaquePatch p U η) (h : W ⊆ U) :
    PlaquePatch p W η := by
  obtain ⟨L, K, hK, hb, hi, hh⟩ := hp.projection
  exact ⟨fun x hx ↦ hp.center x (h hx), hp.regular.reindex (fun a : W ↦ ⟨a.1, h a.property⟩),
    L, K, hK, fun x hx ↦ hb x (h hx), fun x hx ↦ hi x (h hx),
    fun x hx y hy ↦ hh x (h hx) y (h hy)⟩

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [FiniteDimensional ℝ E]
    {z : M} {ι : Type*} {J : ι → Type*} [∀ i, NormedAddCommGroup (J i)]
    [∀ i, NormedSpace ℝ (J i)]

/-- In the manifold version of the plaque test the pullback need only be
continuous near the chosen point. The parameter spaces may vary. -/
theorem contMDiffAt_of_plaques [FiniteDimensional ℝ V] {f : M → V}
    (hc : ∀ᶠ y in 𝓝 z, ContinuousAt f y) (p : ∀ i, E → J i → E)
    (hU : U ∈ 𝓝 (extChartAt I z z)) (hη : 0 < η) (hη' : η ≤ 1)
    (hp : ∀ i, PlaquePatch (p i) U η)
    (hspan : (⨆ i, plaqueTangent (p i) (extChartAt I z z)) = ⊤)
    (hf : ∀ i, (UniformNear fun b : U ↦ fun t : J i ↦
      f ((extChartAt I z).symm (p i b t)) = f ((extChartAt I z).symm b)) ∨
      UniformlySmooth (fun b : U ↦ f ∘ (extChartAt I z).symm ∘ p i b)) :
    ContMDiffAt I 𝓘(ℝ, V) ∞ f z := by
  let e := extChartAt I z
  have he : ContinuousOn e.symm e.target := continuousOn_extChartAt_symm z
  have ht : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by
    simpa [e] using (he.continuousAt (extChartAt_target_mem_nhds z)).tendsto
  have hb : ∀ᶠ b in 𝓝 (e z), ‖f (e.symm b)‖ < ‖f z‖ + 1 :=
    (hc.self_of_nhds.tendsto.comp ht).norm.eventually (gt_mem_nhds (lt_add_one _))
  let W := {b | b ∈ U ∧ b ∈ e.target ∧ ContinuousAt f (e.symm b) ∧ ‖f (e.symm b)‖ < ‖f z‖ + 1}
  have hw : W ∈ 𝓝 (e z) :=
    inter_mem hU (inter_mem (extChartAt_target_mem_nhds z) ((ht.eventually hc).and hb))
  have hsub : W ⊆ U := fun _ h ↦ h.1
  have ho : IsOpen e.target := (chartAt H z).isOpen_extend_target
  have hcont : ContinuousOn (f ∘ e.symm) W := fun _ h ↦
    (h.2.2.1.comp (he.continuousAt (ho.mem_nhds h.2.1))).continuousWithinAt
  have hd : ContDiffAt ℝ ∞ (f ∘ e.symm) (e z) := by
    apply contDiffAt_of_plaques p hw hcont hη hη' (fun i ↦ (hp i).restrict hsub) hspan
    intro i
    rcases hf i with ⟨r, hr, h⟩ | h
    · have hs : UniformlySmooth (fun b : W ↦ fun _ : J i ↦ f (e.symm b)) :=
        UniformlySmooth.constants (C := ‖f z‖ + 1) fun b ↦ b.property.2.2.2.le
      exact hs.congr ⟨r, hr, fun b t ht ↦ (h ⟨b.1, hsub b.property⟩ t ht).symm⟩
    · exact h.reindex fun b : W ↦ ⟨b.1, hsub b.property⟩
  apply ((contMDiffAt_iff_contDiffAt.mpr hd).comp z contMDiffAt_extChartAt).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := I) z] with y hy
  exact congrArg f (e.left_inv hy).symm

variable {G Y P : Type*} [Group G] [TopologicalSpace Y]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {q : M → Y} {R : RightTranslations G M} {n : ℕ} {a : TransverseChart P Y n}
    {x : M} {c : P → G}

/-- The ambient pullback is smooth if every spanning plaque stays in a
fiber or admits a uniformly smooth comparison into a compact part of the
reference plaque on which the transverse coordinate is a submersion. -/
theorem TransverseChart.pullback_at_of_plaques (h : R.PreservesFibers q)
    (hq : Continuous q) (hz : q z ∈ a.chart.source)
    (ha : ∀ w, a.projection w = q (R.act (c w) x)) (p : ∀ i, E → J i → E)
    (hU : U ∈ 𝓝 (extChartAt I z z)) (hη : 0 < η) (hη' : η ≤ 1)
    (hp : ∀ i, PlaquePatch (p i) U η)
    (hspan : (⨆ i, plaqueTangent (p i) (extChartAt I z z)) = ⊤)
    (he : ∀ i, (UniformNear fun b : U ↦ fun t : J i ↦
      q ((extChartAt I z).symm (p i b t)) = q ((extChartAt I z).symm b)) ∨
      ∃ (g : U → J i → P) (K : Set P), UniformlySmooth g ∧ IsCompact K ∧
        (∀ w ∈ K, IsSubmersionAt 𝓘(ℝ, P) 𝓘(ℝ, a.slice) ∞ (a.chart ∘ a.projection) w) ∧
        UniformNear (fun b : U ↦ fun t : J i ↦ g b t ∈ K ∧
          ∃ y, q y = q x ∧ (extChartAt I z).symm (p i b t) = R.act (c (g b t)) y)) :
    ContMDiffAt I 𝓘(ℝ, a.slice) ∞ (a.chart ∘ q) z := by
  refine contMDiffAt_of_plaques ?_ p hU hη hη' hp hspan ?_
  · filter_upwards [hq.continuousAt.eventually (a.chart.open_source.mem_nhds hz)] with w hw
    exact (a.chart.continuousAt hw).comp hq.continuousAt
  intro i
  rcases he i with hc | ⟨g, K, hg, hK, hs, hm⟩
  · exact Or.inl (hc.mono fun _ _ ht ↦ congrArg a.chart ht)
  right
  have hu : ∀ w ∈ K, ContDiffAt ℝ ∞ (a.chart ∘ a.projection) w := fun w hw ↦
    contMDiffAt_iff_contDiffAt.mp (hs w hw).contMDiffAt
  apply (hg.comp_on_compact hK hu (hm.mono fun _ _ ht ↦ ht.1)).congr
  apply hm.mono
  rintro b t ⟨_, y, hy, hb⟩
  exact congrArg a.chart ((ha _).trans ((h hy _).symm.trans (congrArg q hb.symm)))

end SmoothDynamics.RankOne
