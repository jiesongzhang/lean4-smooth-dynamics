import TheoremBBridge.VerticalTransform

/-!
# Local sheets without prescribed coordinates

The sheet is parametrized in any C¹ chart in the covering space.
Its tangent plane at the origin contains both line directions.
The strong arcs and center curves lie locally in its image.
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

structure CenterPlaques (Q : SmoothFrame 3 M V)
    (C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)) (proj : V → M)
    (G : (ℝ × ℝ) → V) (γ : (ℝ × ℝ) → ℝ → V) : Prop where
  start : ∀ᶠ p in 𝓝 (0 : D), γ p 0 = G p
  regular : deriv (γ 0) 0 ≠ 0
  continuous : ContinuousAt (fun q : Y => γ q.1 q.2) 0
  first : ContinuousAt (fun q : Y => deriv (γ q.1) q.2) 0
  second : ContinuousAt (fun q : Y => deriv (deriv (γ q.1)) q.2) 0
  smooth : ∀ᶠ q in 𝓝 (0 : Y), ContDiffAt ℝ 2 (γ q.1) q.2
  tangent : ∀ᶠ q in 𝓝 (0 : Y), Q.q (proj (γ q.1 q.2)) (deriv (γ q.1) q.2) ∈ C (proj (γ q.1 q.2))
  contained : ∀ S ∈ 𝓝 (0 : D), ∀ᶠ q in 𝓝 (0 : Y), γ q.1 q.2 ∈ G '' S

structure Sheet (Q : SmoothFrame 3 M V)
    (C U : ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
    (proj : V → M) (arc : M → ℝ → M) (G : (ℝ × ℝ) → V) : Prop where
  smooth : ContDiffAt ℝ 1 G 0
  plane : ∀ w, Q.q (proj (G 0)) w ∈ C (proj (G 0)) ∨ Q.q (proj (G 0)) w ∈ U (proj (G 0)) →
    w ∈ Set.range (fderiv ℝ G 0)
  strong : StrongSaturated arc (proj ∘ G)
  center : ∃ γ, CenterPlaques Q C proj G γ

open SheetCoordinates

set_option maxHeartbeats 1700000 in
theorem Sheet.graph (h : Sheet Q C U proj arc G)
    (hC : InvariantTangentLine 3 f C) (hU : InvariantTangentLine 3 f U)
    (hz : Transverse Q C z) (hu : Transverse Q U u)
    (hct : ∀ x w, Q.q x w ∈ C x → |u w| ≤ |z w| / 3)
    (hut : ∀ x w, Q.q x w ∈ U x → |z w| ≤ |u w| / 3) :
    ∃ F : (ℝ × ℝ) → V, F 0 = G 0 ∧ GraphGerm Q C proj z u arc F := by
  let x := proj (G 0)
  obtain ⟨v,hv,hv'⟩ := Q.exists_unit hC x
  obtain ⟨w,hw,hw'⟩ := Q.exists_unit hU x
  have hs := onto (h.plane v (.inl hv')) (h.plane w (.inr hw'))
    (hz _ _ hv' (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)))
    (hu _ _ hw' (norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)))
    (hct _ _ hv') (hut _ _ hw')
  obtain ⟨σ,h0,hσ,hl,hr⟩ := SheetCoordinates.inverse h.smooth hs
  let F := G ∘ σ
  have hF : F 0 = G 0 := congrArg G h0
  have ht : Tendsto σ (𝓝 0) (𝓝 0) := by simpa only [h0] using hσ.continuousAt.tendsto
  let τ (q : Y) := (σ q.1,q.2)
  have hτ : ContinuousAt τ 0 :=
    (hσ.continuousAt.comp (f := fun q : Y => q.1) continuousAt_fst).prodMk continuousAt_snd
  have hτ' : Tendsto τ (𝓝 0) (𝓝 0) := by
    simpa only [show τ 0 = 0 from Prod.ext h0 rfl] using hτ.tendsto
  refine ⟨F,hF,?_,?_,?_,?_⟩
  · exact (show ContDiffAt ℝ 1 G (σ 0) by rw [h0]; exact h.smooth).comp _ hσ
  · filter_upwards [hr] with p hp
    rw [hF]
    exact hp
  · intro S hS
    have hc : ContinuousAt (coord z u G) 0 :=
      (z.prod u).continuous.continuousAt.comp (h.smooth.continuousAt.sub continuousAt_const)
    have hc' : Tendsto (coord z u G) (𝓝 0) (𝓝 0) :=
      by simpa only [show coord z u G 0 = 0 by simp [coord]] using hc.tendsto
    filter_upwards [hτ'.eventually (h.strong _ (inter_mem hl (hc' hS)))] with q hq
    obtain ⟨p,⟨hp,hp'⟩,he⟩ := hq
    refine ⟨coord z u G p,hp',?_⟩
    change proj (G (σ (coord z u G p))) = _
    rw [show σ (coord z u G p) = p from hp]
    exact he
  obtain ⟨δ,hδ⟩ := h.center
  refine ⟨δ ∘ σ, ht.eventually hδ.start, ?_, ?_, ?_, ?_, hτ'.eventually hδ.smooth,
    hτ'.eventually hδ.tangent, ?_⟩
  · rw [Function.comp_apply,h0]
    exact hδ.regular
  · exact hδ.continuous.comp_of_eq (f := τ)
      (show ContinuousAt τ 0 from hτ) (by exact Prod.ext h0 rfl)
  · exact hδ.first.comp_of_eq (f := τ) hτ (by exact Prod.ext h0 rfl)
  · exact hδ.second.comp_of_eq (f := τ) hτ (by exact Prod.ext h0 rfl)
  · filter_upwards [hτ'.eventually (hδ.contained _ hl)] with q hq
    obtain ⟨p,hp,he⟩ := hq
    change G p = (δ ∘ σ) q.1 q.2 at he
    rw [hF,← he]
    exact congrArg G (show σ (coord z u G p) = p from hp)

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

def HasSheets (μ : Measure M) (Q : SmoothFrame 3 M V)
    (C U : ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
    (proj : V → M) (arc : M → ℝ → M) : Prop :=
  ∃ᶠ x in ae μ, ∃ G : (ℝ × ℝ) → V, proj (G 0) = x ∧ Sheet Q C U proj arc G

theorem HasSheets.disks (h : HasSheets μ Q C U proj arc) (hp : Continuous proj)
    (hC : InvariantTangentLine 3 f C) (hU : InvariantTangentLine 3 f U)
    (hz : Transverse Q C z) (hu : Transverse Q U u)
    (hct : ∀ x w, Q.q x w ∈ C x → |u w| ≤ |z w| / 3)
    (hut : ∀ x w, Q.q x w ∈ U x → |z w| ≤ |u w| / 3) :
    HasGraphDisks μ Q C proj z u arc := by
  refine HasGraphGerms.disks ?_ hp hz
  unfold HasSheets at h
  refine h.mono ?_
  rintro x ⟨G,hG,hg⟩
  obtain ⟨F,hF,hf⟩ := hg.graph hC hU hz hu hct hut
  exact ⟨F,(congrArg proj hF).trans hG,hf⟩

end
end LedrappierYoung.Vertical
