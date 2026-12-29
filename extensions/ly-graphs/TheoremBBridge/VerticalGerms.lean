import TheoremBBridge.VerticalFamily

/-!
# The local graph input for Theorem D

Each graph is used only as a germ. Strong saturation and the center
curves are unaffected by changing its values away from the origin.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory
open RenormalisationCLT.Pesin InvariantGraphs
open LedrappierYoung.StrongArc

variable {M V : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : ℝ} {f : C1PlusHolderDiffeo I(3) M α}
    {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {Q : SmoothFrame 3 M V} {z : V →L[ℝ] ℝ}
    {U : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {arc : M → ℝ → M}

local notation "A" => 𝓘(ℝ, ℝ × ℝ)



variable {u : V →L[ℝ] ℝ} {G : ℝ × ℝ → V} {proj : V → M}
    {γ : ℝ × ℝ → ℝ → V}

local notation "D" => ℝ × ℝ
local notation "Y" => (ℝ × ℝ) × ℝ


theorem CenterFamily.congr {F : (ℝ × ℝ) → V} (h : CenterFamily Q C proj z u G γ)
    (he : F =ᶠ[𝓝 0] G) : CenterFamily Q C proj z u F γ := by
  refine ⟨?_,h.regular,h.continuous,h.first,h.second,h.smooth,h.tangent,?_⟩
  · filter_upwards [h.start,he] with p hp hp' using hp.trans hp'.symm
  let c (q : Y) := (z (γ q.1 q.2 - G 0),u (γ q.1 q.2 - G 0))
  have hc : ContinuousAt c 0 := (z.continuous.continuousAt.comp
    (h.continuous.sub continuousAt_const)).prodMk
      (u.continuous.continuousAt.comp (h.continuous.sub continuousAt_const))
  have h0 : c 0 = 0 := by
    change (z (γ 0 0 - G 0),u (γ 0 0 - G 0)) = (0,0)
    simp [h.start.self_of_nhds]
  have hv : Tendsto c (𝓝 0) (𝓝 0) := h0 ▸ hc.tendsto
  filter_upwards [h.contained,hv.eventually he] with q hq hh
  rw [he.eq_of_nhds]
  exact hh.trans hq

omit [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M] [RiemannianBundle TX(3,M)] in
theorem StrongSaturated.congr {B F : ℝ × ℝ → M} (h : StrongSaturated arc B)
    (he : F =ᶠ[𝓝 0] B) : StrongSaturated arc F := by
  intro S hS
  let T := {p | F p = B p}
  have ht : T ∈ 𝓝 0 := he
  have hp : ∀ᶠ q in 𝓝 (0 : Y), F q.1 = B q.1 :=
    show ∀ᶠ q in 𝓝 (0 : Y), q.1 ∈ T from continuous_fst.continuousAt ht
  filter_upwards [hp,h (S ∩ T) (inter_mem hS ht)] with q hq hh
  rw [hq]
  obtain ⟨p,⟨hp',hp''⟩,he'⟩ := hh
  exact ⟨p,hp',Eq.trans hp'' he'⟩

/-- The C¹ graph, local strong saturation and a germ of center curves. -/
structure GraphGerm (Q : SmoothFrame 3 M V)
    (C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
    (proj : V → M) (z u : V →L[ℝ] ℝ) (arc : M → ℝ → M) (G : (ℝ × ℝ) → V) : Prop where
  smooth : ContDiffAt ℝ 1 G 0
  coordinates : ∀ᶠ p in 𝓝 (0 : D), (z (G p - G 0),u (G p - G 0)) = p
  saturated : StrongSaturated arc (proj ∘ G)
  center : ∃ γ, CenterFamily Q C proj z u G γ

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

def HasGraphGerms (μ : Measure M) (Q : SmoothFrame 3 M V)
    (C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
    (proj : V → M) (z u : V →L[ℝ] ℝ) (arc : M → ℝ → M) : Prop :=
  ∃ᶠ x in ae μ, ∃ G : ℝ × ℝ → V, proj (G 0) = x ∧ GraphGerm Q C proj z u arc G

theorem HasGraphGerms.disks (h : HasGraphGerms μ Q C proj z u arc)
    (hp : Continuous proj) (hz : Transverse Q C z) : HasGraphDisks μ Q C proj z u arc := by
  classical
  unfold HasGraphGerms at h
  refine h.mono ?_
  rintro x ⟨G,hx,hg⟩
  obtain ⟨S,hS,ho,h0⟩ := mem_nhds_iff.mp (hg.smooth.eventually (by simp))
  let F := S.piecewise G (fun _ => G 0)
  have he : F =ᶠ[𝓝 0] G := (ho.eventually_mem h0).mono (fun _ hq => piecewise_eq_of_mem _ _ _ hq)
  have he' : (proj ∘ F) =ᶠ[𝓝 0] proj ∘ G := he.fun_comp _
  have hc : ∀ᶠ p in 𝓝 (0 : D), (z (F p - F 0),u (F p - F 0)) = p := by
    filter_upwards [hg.coordinates,he] with p hq hp'
    rw [hp',he.eq_of_nhds]
    exact hq
  obtain ⟨δ,hδ⟩ := hg.center
  refine ⟨F,(congrArg proj he.eq_of_nhds).trans hx,hg.smooth.congr_of_eventuallyEq he,
    ?_,hc,hg.saturated.congr he',(hδ.congr he).curves hz hc⟩
  have ha : ContinuousOn (proj ∘ G) S := by
    intro p hp'
    exact (hp.continuousAt.comp
      (show ContDiffAt ℝ 1 G p from hS hp').continuousAt).continuousWithinAt
  rw [show proj ∘ F = S.piecewise (proj ∘ G) (fun _ => proj (G 0)) by
    ext p; by_cases hp' : p ∈ S <;> simp [F,hp']]
  exact ha.measurable_piecewise continuousOn_const ho.measurableSet

end
end LedrappierYoung.Vertical
