import TheoremBBridge.VerticalHolder
import RenormalisationCLT.Pesin.Unstable.ManifoldHolderCalculus

/-!
# Hölder estimates through manifold charts

Local C¹ Hölder composition applies even when a section is differentiable
only in a neighborhood of the point in question. For the tangent map the
chart representative is the ordinary tangent lift of the base representative.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

open RenormalisationCLT.Pesin RenormalisationCLT.PesinUnstable.Charts
open scoped ContDiff

section Local

variable {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ A H} {I' : ModelWithCorners ℝ B H'} {I'' : ModelWithCorners ℝ C H''}
    [I.Boundaryless] [I'.Boundaryless]
    {M N Z : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Z]
    [ChartedSpace H M] [ChartedSpace H' N] [ChartedSpace H'' Z]
    {β : ℝ} {f : M → N} {g : N → Z} {x : M}

omit [I'.Boundaryless] in
theorem local_two (hf : ContMDiffAt I I' 2 f x) (hb : β ≤ 1) :
    HolderAt (writtenInExtChartAt I I' x f) β (extChartAt I x x) := by
  refine .of_two ?_ hb
  simpa only [writtenInExtChartAt, I.range_eq_univ, contDiffWithinAt_univ] using
    (contMDiffAt_iff.mp hf).2

omit [I'.Boundaryless] in
theorem local_comp (hc : ContinuousAt f x) (hb : 0 ≤ β)
    (hf : HolderAt (writtenInExtChartAt I I' x f) β (extChartAt I x x))
    (hg : HolderAt (writtenInExtChartAt I' I'' (f x) g) β (extChartAt I' (f x) (f x))) :
    HolderAt (writtenInExtChartAt I I'' x (g ∘ f)) β (extChartAt I x x) := by
  have he : writtenInExtChartAt I I' x f (extChartAt I x x) =
      extChartAt I' (f x) (f x) := by simp [writtenInExtChartAt]
  rw [← he] at hg
  have h := hg.comp hf hb
  have hh := writtenInExtChartAt_comp (I := I) (I' := I') (I'' := I'') (g := g)
    hc.continuousWithinAt (s := univ)
  simp only [I.range_eq_univ, preimage_univ, inter_self, nhdsWithin_univ] at hh
  exact ⟨h.regular.congr_of_eventuallyEq hh, h.estimate.congr hh.symm.fderiv⟩

omit [I.Boundaryless] [I'.Boundaryless] in
theorem local_congr {f' : M → N} (he : f =ᶠ[𝓝 x] f')
    (hf : HolderAt (writtenInExtChartAt I I' x f) β (extChartAt I x x)) :
    HolderAt (writtenInExtChartAt I I' x f') β (extChartAt I x x) := by
  have h : writtenInExtChartAt I I' x f =ᶠ[𝓝 (extChartAt I x x)] writtenInExtChartAt I I' x f' := by
    have ht := (continuousAt_extChartAt_symm (I := I) x).tendsto
    rw [extChartAt_to_inv] at ht
    filter_upwards [ht.eventually he] with u hu
    simp only [writtenInExtChartAt, Function.comp_apply, he.eq_of_nhds, hu]
  exact ⟨hf.regular.congr_of_eventuallyEq h.symm, hf.estimate.congr h.fderiv⟩

end Local

variable {M : Type} {k : ℕ} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] {β : ℝ} {f : M → M}

local notation "TM" => TangentBundle I(k) M

private theorem tangent_patch {p q : TM} (hq : q.1 ∈ (chartAt E(k) p.1).source) :
    extChartAt I(k).tangent p q =
      (chartAt E(k) p.1 q.1, frame k p.1 q.1 hq q.2) := by
  refine Prod.ext rfl ?_
  exact (congrFun (Trivialization.continuousLinearEquivAt_apply ℝ
    (trivializationAt E(k) TX(k,M) p.1) q.1 hq) q.2).symm

theorem tangent_patch_map (hf : ContMDiff I(k) I(k) 1 f) {p q : TM}
    (hq : q.1 ∈ (chartAt E(k) p.1).source)
    (hq' : f q.1 ∈ (chartAt E(k) (f p.1)).source) :
    extChartAt I(k).tangent (tangentMap I(k) I(k) f p) (tangentMap I(k) I(k) f q) =
      tangentLift ((chartAt E(k) (f p.1)) ∘ f ∘ (chartAt E(k) p.1).symm)
        (extChartAt I(k).tangent p q) := by
  rw [tangent_patch hq, tangent_patch (p := tangentMap I(k) I(k) f p)
    (q := tangentMap I(k) I(k) f q) hq']
  unfold tangentLift
  simp only [Function.comp_apply, (chartAt E(k) p.1).left_inv hq]
  rw [coordinate_matrix hf _ _ _ hq hq']
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- Near a tangent vector the preferred coordinate representative of the
tangent map agrees with the ordinary lifted coordinate map. -/
theorem tangent_patch_germ (hf : ContMDiff I(k) I(k) 1 f) (p : TM) :
    writtenInExtChartAt I(k).tangent I(k).tangent p (tangentMap I(k) I(k) f)
      =ᶠ[𝓝 (extChartAt I(k).tangent p p)]
        tangentLift ((chartAt E(k) (f p.1)) ∘ f ∘ (chartAt E(k) p.1).symm) := by
  let A := extChartAt I(k).tangent p
  let F := tangentMap I(k) I(k) f
  have hu : A.target ∈ 𝓝 (A p) := by
    simpa only [ModelWithCorners.range_eq_univ, nhdsWithin_univ] using
      (extChartAt_target_mem_nhdsWithin (I := I(k).tangent) p)
  have ht := (continuousAt_extChartAt_symm (I := I(k).tangent) p).tendsto
  rw [extChartAt_to_inv] at ht
  have hy := ((hf.continuous_tangentMap le_rfl).tendsto p).comp ht
  have hmem := hy.eventually (eventually_mem_set.mpr
    (extChartAt_source_mem_nhds (I := I(k).tangent) (F p)))
  filter_upwards [hu, hmem] with a ha ha'
  have hq := A.map_target ha
  change A.symm a ∈ (extChartAt I(k).tangent p).source at hq
  change F (A.symm a) ∈ (extChartAt I(k).tangent (F p)).source at ha'
  rw [extChartAt_source, TangentBundle.mem_chart_source_iff] at hq ha'
  have he := tangent_patch_map hf (p := p) (q := A.symm a) hq ha'
  rw [show extChartAt I(k).tangent p (A.symm a) = a from A.right_inv ha] at he
  exact he

theorem tangent_holder (hf : IsContMDiffHolder I(k) I(k) 2 β f)
    (hβ : 0 < β) (hβ' : β ≤ 1) (p : TM) :
    HolderAt (writtenInExtChartAt I(k).tangent I(k).tangent p (tangentMap I(k) I(k) f))
      β (extChartAt I(k).tangent p p) := by
  have h1 := hf.1.of_le (show (1 : ℕ∞ω) ≤ (2 : ℕ) by decide)
  have he := tangent_patch_germ h1 p
  have hl := holder_tangent_chart hf hβ hβ' p.1 (extChartAt I(k).tangent p p).2
  exact ⟨hl.regular.congr_of_eventuallyEq he, hl.estimate.congr he.symm.fderiv⟩

end
end LedrappierYoung.Vertical
