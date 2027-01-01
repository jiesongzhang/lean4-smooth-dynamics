/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.NeutralOrbit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A transverse slice to the neutral action

Choose a complement to the orbit differential at one point. Acting on
the resulting affine slice gives smooth product coordinates near that
point. Local uniqueness of these coordinates identifies the fibers of
the transverse coordinate with short orbits.
-/

@[expose] public section

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smooth_chart_of_invertible [CompleteSpace P] {f : P → E}
    (hs : ∀ᶠ p in 𝓝 (0 : P), ContDiffAt ℝ ∞ f p)
    (hi : (fderiv ℝ f 0).IsInvertible) :
    ∃ c : OpenPartialHomeomorph P E, ⇑c = f ∧ 0 ∈ c.source ∧
      ContDiffOn ℝ ∞ c c.source ∧ ContDiffOn ℝ ∞ c.symm c.target := by
  have h₀ := hs.self_of_nhds
  have hreg := (h₀.continuousAt_fderiv (by simp)).tendsto.eventually hi.eventually_nhds
  obtain ⟨U, hU, hu, h0⟩ := mem_nhds_iff.mp (hs.and hreg)
  obtain ⟨A, ha⟩ := hi
  have hd : HasFDerivAt f A.toContinuousLinearMap 0 := by
    rw [ha]
    exact (h₀.differentiableAt (by simp)).hasFDerivAt
  let c := (h₀.toOpenPartialHomeomorph f hd (by simp)).restrOpen U hu
  have hs' {p} (hp : p ∈ c.source) : ContDiffAt ℝ ∞ c p ∧ (fderiv ℝ c p).IsInvertible :=
    hU hp.2
  refine ⟨c, rfl, ⟨h₀.mem_toOpenPartialHomeomorph_source hd (by simp), h0⟩,
    fun _ hp ↦ (hs' hp).1.contDiffWithinAt, ?_⟩
  intro y hy
  obtain ⟨hc, L, hL⟩ := hs' (c.map_target hy)
  have h' : HasFDerivAt c L.toContinuousLinearMap (c.symm y) := by
    rw [hL]
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  exact (c.contDiffAt_symm hy h' hc).contDiffWithinAt

/-- A linear left inverse to the orbit differential selects the
transverse subspace as its kernel. -/
theorem exists_orbit_complement [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    {D : P →L[ℝ] E} (hi : Injective D) :
    ∃ V : Submodule ℝ E, (V.subtypeL.coprod D).IsInvertible := by
  obtain ⟨L, hL⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hl (u : P) : L (D u) = u := DFunLike.congr_fun hL u
  let V := LinearMap.ker L
  let A := V.subtypeL.coprod D
  have hA (p : V × P) : A p = (p.1 : E) + D p.2 := rfl
  have he (p : V × P) : L (A p) = p.2 := by
    have hv : L p.1 = 0 := p.1.property
    rw [hA, map_add, hv, zero_add, hl]
  have hi' : Injective A := by
    intro p q hpq
    have h : p.2 = q.2 := by rw [← he p, hpq, he]
    refine Prod.ext (Subtype.ext ?_) h
    rw [hA, hA, h] at hpq
    exact add_right_cancel hpq
  have hs : Surjective A := by
    intro y
    have hv : y - D (L y) ∈ V := by
      change L (y - D (L y)) = 0
      rw [map_sub, hl, sub_self]
    exact ⟨(⟨_, hv⟩, L y), sub_add_cancel y _⟩
  exact ⟨V, (LinearEquiv.ofBijective A.toLinearMap ⟨hi', hs⟩).toContinuousLinearEquiv, rfl⟩

variable {G : Type*} [Group G] [TopologicalSpace G] {e : G ≃ₜ P} {S : G → E → E}
    {x : E} {V : Submodule ℝ E}

/-- Smooth product coordinates near a point of the action. The first
coordinate parametrizes the affine slice and the second the orbit. -/
structure NeutralSlice (e : G ≃ₜ P) (S : G → E → E) (x : E) (V : Submodule ℝ E) where
  /-- Product chart with values in the original plaque. -/
  chart : OpenPartialHomeomorph (V × P) E
  /-- The forward map acts on the chosen affine slice. -/
  action : ∀ p, chart p = S (e.symm p.2) (x + p.1)
  /-- The starting point belongs to the coordinate patch. -/
  source : 0 ∈ chart.source
  /-- The chart is centered at the specified point. -/
  center : chart 0 = x
  /-- The coordinate map is smooth on the entire patch. -/
  forward : ContDiffOn ℝ ∞ chart chart.source
  /-- The transverse and orbit parameters vary smoothly on the patch. -/
  backward : ContDiffOn ℝ ∞ chart.symm chart.target

/-- The slice construction needs only a smooth local action map and
the infinitesimal injectivity at one point. -/
theorem neutral_slice_of_immersion [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    (he : e.symm 0 = 1) (h₁ : S 1 =ᶠ[𝓝 x] id)
    (hs : ∀ᶠ z : P × E in 𝓝 (0, x), ContDiffAt ℝ ∞ (fun p : P × E ↦ S (e.symm p.1) p.2) z)
    (hi : Injective (fderiv ℝ (fun u ↦ S (e.symm u) x) 0)) :
    ∃ V : Submodule ℝ E, Nonempty (NeutralSlice e S x V) := by
  let D := fderiv ℝ (fun u ↦ S (e.symm u) x) 0
  obtain ⟨V, hV⟩ := exists_orbit_complement (D := D) hi
  let := FiniteDimensional.completeSpace ℝ (V × P)
  let A := fun p : V × P ↦ (p.2, x + (p.1 : E))
  let f := fun p : V × P ↦ S (e.symm p.2) (x + (p.1 : E))
  have ha : ContDiff ℝ ∞ A :=
    contDiff_snd.prodMk (contDiff_const.add (V.subtypeL.contDiff.comp contDiff_fst))
  have ha0 : A 0 = (0, x) := by simp [A]
  have hf : ∀ᶠ p in 𝓝 (0 : V × P), ContDiffAt ℝ ∞ f p := by
    have ht : Tendsto A (𝓝 0) (𝓝 (0, x)) := ha0 ▸ ha.continuous.tendsto 0
    filter_upwards [ht.eventually hs] with p hp using hp.comp p ha.contDiffAt
  have hd := (hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hleft (v : V) : fderiv ℝ f 0 (v, 0) = v := by
    have ht : Tendsto (fun w : V ↦ x + (w : E)) (𝓝 0) (𝓝 x) := by
      have hc : Continuous (fun w : V ↦ x + (w : E)) :=
        continuous_const.add V.subtypeL.continuous
      simpa only [Submodule.coe_zero, add_zero] using hc.tendsto 0
    have h : (f ∘ fun w : V ↦ (w, (0 : P))) =ᶠ[𝓝 0] fun w ↦ x + (w : E) := by
      filter_upwards [ht.eventually h₁] with w hw
      change S (e.symm 0) (x + (w : E)) = _
      rw [he]
      exact hw
    have h' := hd.comp (0 : V) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : V) (0 : P))
    exact DFunLike.congr_fun (h'.unique
      ((V.subtypeL.hasFDerivAt.const_add x).congr_of_eventuallyEq h)) v
  have hright (u : P) : fderiv ℝ f 0 (0, u) = D u := by
    have h : (f ∘ fun w : P ↦ ((0 : V), w)) = (fun w ↦ S (e.symm w) x) := by
      funext w
      simp only [Function.comp_apply, f, Submodule.coe_zero, add_zero]
    have h' := hd.comp (0 : P) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : V) (0 : P))
    rw [h] at h'
    exact DFunLike.congr_fun h'.fderiv.symm u
  have heq : fderiv ℝ f 0 = V.subtypeL.coprod D := by
    apply ContinuousLinearMap.ext
    rintro ⟨v, u⟩
    change fderiv ℝ f 0 (v, u) = (v : E) + D u
    rw [← hleft, ← hright, ← map_add]
    simp
  obtain ⟨c, hcf, hc, hcs, hci⟩ := smooth_chart_of_invertible hf (heq.symm ▸ hV)
  refine ⟨V, ⟨⟨c, congrFun hcf, hc, ?_, hcs, hci⟩⟩⟩
  rw [hcf]
  change S (e.symm (0 : P)) (x + ((0 : V) : E)) = x
  rw [he, Submodule.coe_zero, add_zero]
  exact h₁.self_of_nhds

section Averaging

variable [T2Space G] [IsTopologicalGroup G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [MeasurableMul G] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

/-- Starting with a continuously varying family of smooth plaque maps,
construct a transverse slice using the averaging and orbit arguments. -/
theorem exists_neutral_slice (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant] (e : G ≃ₜ P) (he : e.symm 0 = 1)
    (hdiv : ContDiff ℝ ∞ (fun p : P × P ↦ e (e.symm p.1 * (e.symm p.2)⁻¹)))
    (hline : ∀ (v : P) (t s : ℝ), e.symm ((t + s) • v) = e.symm (t • v) * e.symm (s • v))
    (S : G → E → E) (hs : SmoothSlices S) (x : E) (h₁ : S 1 =ᶠ[𝓝 x] id)
    (hmul : ∀ᶠ p : G × P × E in 𝓝 (1, 0, x),
      S p.1 (S (e.symm p.2.1) p.2.2) = S (p.1 * e.symm p.2.1) p.2.2)
    (hfree : ∀ᶠ u in 𝓝 (0 : P), S (e.symm u) x = x → u = 0) :
    ∃ V : Submodule ℝ E, Nonempty (NeutralSlice e S x V) := by
  obtain ⟨_, hi, _⟩ := neutral_orbit_inverse μ e he hdiv hline S hs x h₁ hmul hfree
  refine neutral_slice_of_immersion he h₁ ?_ hi
  let B := fun p : P × E ↦ S (e.symm p.1) p.2
  have hb : Continuous B :=
    hs.continuous.comp (continuous_snd.prodMk (e.symm.continuous.comp continuous_fst))
  have hb0 : B (0, x) = x := (congrArg (fun g ↦ S g x) he).trans h₁.self_of_nhds
  have ht : Tendsto B (𝓝 (0, x)) (𝓝 x) := by
    simpa only [hb0] using hb.tendsto (0, x)
  have hu : Tendsto (fun p : P × E ↦ ((1 : G), p)) (𝓝 (0, x)) (𝓝 (1, 0, x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually h₁.eventuallyEq_nhds, hu.eventually hmul.eventually_nhds]
    with p hp hmp using smooth_local_neutral_action μ e hdiv S hs p hp hmp

end Averaging

namespace NeutralSlice

variable (s : NeutralSlice e S x V)

/-- The first coordinate is constant on short orbits. -/
def transverse (y : E) : V := (s.chart.symm y).1

/-- The group element carrying the point of the affine slice to the given point. -/
def parameter (y : E) : G := e.symm (s.chart.symm y).2

omit [Group G] in
theorem target : x ∈ s.chart.target := by
  have h := s.chart.map_source s.source
  rw [s.center] at h
  exact h

omit [Group G] in
theorem inverse_center : s.chart.symm x = 0 := by
  exact (congrArg s.chart.symm s.center.symm).trans (s.chart.left_inv s.source)

omit [Group G] in
theorem transverse_center : s.transverse x = 0 := by
  rw [transverse, s.inverse_center]
  rfl

theorem parameter_center (he : e.symm 0 = 1) : s.parameter x = 1 := by
  rw [parameter, s.inverse_center]
  exact he

omit [Group G] in
theorem smooth_transverse : ContDiffOn ℝ ∞ s.transverse s.chart.target :=
  contDiff_fst.comp_contDiffOn s.backward

omit [Group G] in
theorem continuousAt_transverse : ContinuousAt s.transverse x :=
  s.smooth_transverse.continuousOn.continuousAt (s.chart.open_target.mem_nhds s.target)

omit [Group G] in
theorem continuousAt_parameter : ContinuousAt s.parameter x :=
  e.symm.continuous.continuousAt.comp (s.chart.symm.continuousAt s.target).snd

omit [Group G] in
theorem reconstruct {y : E} (hy : y ∈ s.chart.target) :
    S (s.parameter y) (x + s.transverse y) = y :=
  (s.action (s.chart.symm y)).symm.trans (s.chart.right_inv hy)

/-- The affine slice is a local section of the transverse coordinate. -/
theorem section_germ (he : e.symm 0 = 1) (h₁ : S 1 =ᶠ[𝓝 x] id) :
    ∀ᶠ v : V in 𝓝 0, s.transverse (x + (v : E)) = v := by
  have ht : Tendsto (fun v : V ↦ x + (v : E)) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun v : V ↦ x + (v : E)) := continuous_const.add V.subtypeL.continuous
    simpa only [Submodule.coe_zero, add_zero] using hc.tendsto 0
  have hu : Tendsto (fun v : V ↦ (v, (0 : P))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually h₁, hu.eventually (s.chart.open_source.mem_nhds s.source)]
    with v hv hv'
  have h : s.chart (v, 0) = x + v := by
    rw [s.action, he]
    exact hv
  rw [transverse, ← h, s.chart.left_inv hv']

/-- Surjectivity follows by differentiating the section identity. -/
theorem surjective_transverse (he : e.symm 0 = 1) (h₁ : S 1 =ᶠ[𝓝 x] id) :
    Surjective (fderiv ℝ s.transverse x) := by
  have hd := ((s.smooth_transverse.contDiffAt
    (s.chart.open_target.mem_nhds s.target)).differentiableAt (by simp)).hasFDerivAt
  have h' : HasFDerivAt s.transverse (fderiv ℝ s.transverse x) (x + ((0 : V) : E)) := by
    simpa only [Submodule.coe_zero, add_zero] using hd
  have hd' := h'.comp (0 : V) (V.subtypeL.hasFDerivAt.const_add x)
  have hh := hd'.unique ((hasFDerivAt_id (𝕜 := ℝ) (0 : V)).congr_of_eventuallyEq
    (s.section_germ he h₁))
  exact fun v ↦ ⟨v, DFunLike.congr_fun hh v⟩

variable [IsTopologicalGroup G]

/-- Moving the point changes exactly the group coordinate of the slice chart. -/
theorem move_in_chart (he : e.symm 0 = 1)
    (hmul : ∀ᶠ p : G × P × E in 𝓝 (1, 0, x),
      S p.1 (S (e.symm p.2.1) p.2.2) = S (p.1 * e.symm p.2.1) p.2.2) :
    ∀ᶠ p : G × E in 𝓝 (1, x),
      (s.transverse p.2, e (p.1 * s.parameter p.2)) ∈ s.chart.source ∧
      s.chart (s.transverse p.2, e (p.1 * s.parameter p.2)) = S p.1 p.2 := by
  let R := fun p : G × E ↦ (s.transverse p.2, e (p.1 * s.parameter p.2))
  let T := fun p : G × E ↦ (p.1, (s.chart.symm p.2).2, x + (s.transverse p.2 : E))
  have ht : ContinuousAt (fun p : G × E ↦ s.transverse p.2) (1, x) :=
    s.continuousAt_transverse.comp (f := Prod.snd) (x := ((1 : G), x)) continuousAt_snd
  have hR : ContinuousAt R (1, x) := ht.prodMk
    (e.continuous.continuousAt.comp (continuousAt_fst.mul
      (s.continuousAt_parameter.comp (x := ((1 : G), x)) (f := Prod.snd)
        continuousAt_snd)))
  have he' : e 1 = 0 := (congrArg e he.symm).trans (e.apply_symm_apply _)
  have hR0 : R (1, x) = 0 := by
    simp only [R, s.transverse_center, s.parameter_center he, one_mul, he']
    rfl
  have hT : ContinuousAt T (1, x) :=
    continuousAt_fst.prodMk (((s.chart.symm.continuousAt s.target).comp continuousAt_snd).snd.prodMk
      (continuousAt_const.add (V.subtypeL.continuous.continuousAt.comp ht)))
  have hT0 : T (1, x) = (1, 0, x) := by
    simp only [T, s.transverse_center, s.inverse_center, Prod.snd_zero,
      Submodule.coe_zero, add_zero]
  have hs : Tendsto R (𝓝 (1, x)) (𝓝 0) := by simpa only [hR0] using hR.tendsto
  have hu : Tendsto T (𝓝 (1, x)) (𝓝 (1, 0, x)) := by simpa only [hT0] using hT.tendsto
  have hy : Tendsto (Prod.snd : G × E → E) (𝓝 (1, x)) (𝓝 x) := continuous_snd.tendsto _
  filter_upwards [hs.eventually (s.chart.open_source.mem_nhds s.source), hu.eventually hmul,
    hy.eventually (s.chart.open_target.mem_nhds s.target)] with p hp h hp'
  refine ⟨hp, ?_⟩
  change S p.1 (S (s.parameter p.2) (x + (s.transverse p.2 : E))) =
    S (p.1 * s.parameter p.2) (x + (s.transverse p.2 : E)) at h
  rw [s.reconstruct hp'] at h
  rw [s.action, e.symm_apply_apply]
  exact h.symm

/-- Near the reference point the fibers are precisely short orbits.
The allowed group neighborhood can be chosen inside any prescribed one. -/
theorem short_orbits (he : e.symm 0 = 1)
    (hmul : ∀ᶠ p : G × P × E in 𝓝 (1, 0, x),
      S p.1 (S (e.symm p.2.1) p.2.2) = S (p.1 * e.symm p.2.1) p.2.2)
    {U : Set G} (hU : U ∈ 𝓝 1) :
    ∃ W ∈ 𝓝 (1 : G), W ⊆ U ∧
      ∀ᶠ p : E × E in 𝓝 (x, x),
        s.transverse p.1 = s.transverse p.2 ↔ ∃ g ∈ W, S g p.1 = p.2 := by
  have h := s.move_in_chart he hmul
  rw [nhds_prod_eq] at h
  obtain ⟨W, hW, Y, hY, hmove⟩ := Filter.mem_prod_iff.mp h
  refine ⟨W ∩ U, inter_mem hW hU, inter_subset_right, ?_⟩
  let δ := fun p : E × E ↦ s.parameter p.2 / s.parameter p.1
  have hd : ContinuousAt δ (x, x) :=
    (s.continuousAt_parameter.comp (x := (x, x)) (f := Prod.snd) continuousAt_snd).div'
      (s.continuousAt_parameter.comp (x := (x, x)) (f := Prod.fst) continuousAt_fst)
  have hd0 : δ (x, x) = 1 := by simp only [δ, div_eq_mul_inv, mul_inv_cancel]
  have hdt : Tendsto δ (𝓝 (x, x)) (𝓝 1) := by simpa only [hd0] using hd.tendsto
  have h₁ : Tendsto (Prod.fst : E × E → E) (𝓝 (x, x)) (𝓝 x) := continuous_fst.tendsto _
  have h₂ : Tendsto (Prod.snd : E × E → E) (𝓝 (x, x)) (𝓝 x) := continuous_snd.tendsto _
  filter_upwards [hdt.eventually (inter_mem hW hU), h₁.eventually hY,
    h₂.eventually (s.chart.open_target.mem_nhds s.target)] with p hg hy hz
  have ha (g : G) (hw : g ∈ W) :
      (s.transverse p.1, e (g * s.parameter p.1)) ∈ s.chart.source ∧
      s.chart (s.transverse p.1, e (g * s.parameter p.1)) = S g p.1 :=
    hmove (show (g, p.1) ∈ W ×ˢ Y from ⟨hw, hy⟩)
  constructor
  · intro hq
    refine ⟨δ p, hg, ?_⟩
    have hd' : δ p * s.parameter p.1 = s.parameter p.2 := div_mul_cancel _ _
    rw [← (ha _ hg.1).2, hd', hq, parameter, e.apply_symm_apply]
    exact s.chart.right_inv hz
  · rintro ⟨g, hg', hg''⟩
    have hc := s.chart.left_inv (ha g hg'.1).1
    rw [(ha g hg'.1).2, hg''] at hc
    exact (congrArg Prod.fst hc).symm

end NeutralSlice

end SmoothDynamics.RankOne
