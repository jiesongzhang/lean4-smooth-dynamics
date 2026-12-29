import TheoremBBridge.VerticalCenterCurves

/-!
# Immersed disks from actual local graphs

The strong arc hypothesis is solely set inclusion in the graph as a
germ. The immersion, strong traces and all contraction estimates are
obtained by restriction and differentiation.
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


variable [FiniteDimensional ℝ V] [MeasurableSpace M] [CompactSpace M] [BorelSpace M]
    [IsRiemannianManifold I(3) M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    {μ : Measure M}
    {L : FlatLift Q f z} {hz : Transverse Q C z} {hC : InvariantTangentLine 3 f C}


variable {u : V →L[ℝ] ℝ} {G : ℝ × ℝ → V}

/-- The geometric conditions on a graph over two fixed linear coordinates. -/
structure GraphDisk (Q : SmoothFrame 3 M V) (C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
    (proj : V → M) (z u : V →L[ℝ] ℝ) (arc : M → ℝ → M) (G : ℝ × ℝ → V) : Prop where
  smooth : ContDiffAt ℝ 1 G 0
  measurable : Measurable (proj ∘ G)
  coordinates : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), (z (G p - G 0),u (G p - G 0)) = p
  saturated : StrongSaturated arc (proj ∘ G)
  center : ∃ R > (0:ℝ), ∃ H : ℝ, CenterCurves Q C proj z u G R H

def HasGraphDisks (μ : Measure M) (Q : SmoothFrame 3 M V)
    (C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
    (proj : V → M) (z u : V →L[ℝ] ℝ) (arc : M → ℝ → M) : Prop :=
  ∃ᶠ x in ae μ, ∃ G : ℝ × ℝ → V, proj (G 0) = x ∧ GraphDisk Q C proj z u arc G

private theorem choose_square {S : Set (ℝ × ℝ)} (hs : S ∈ 𝓝 0)
    {R r k : ℝ} (hR : 0 < R) (hr : 0 < r) (hk : 0 < k) :
    ∃ ρ > (0:ℝ), ρ ≤ R ∧ ρ ≤ r ∧ 2*ρ < k*(r/2) ∧ square ρ ⊆ S := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between (lt_min hδ (lt_min hR
    (lt_min hr (show 0 < k*(r/2)/2 by positivity))))
  simp only [lt_min_iff] at hρ'
  refine ⟨ρ,hρ,hρ'.2.1.le,hρ'.2.2.1.le,by linarith [hρ'.2.2.2],?_⟩
  intro p hp
  apply hsub
  rw [Metric.mem_ball,Prod.dist_eq]
  change max (dist p.1 0) (dist p.2 0) < δ
  rw [Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]
  exact (max_le (abs_le.mpr hp.1) (abs_le.mpr hp.2)).trans_lt hρ'.1

set_option maxHeartbeats 1700000 in
theorem GraphDisk.planar (h : GraphDisk Q C L.proj z u arc G) (hC : InvariantTangentLine 3 f C)
    (hU : InvariantTangentLine 3 f U) (D : StrongArcs 3 f arc U)
    (hz : Transverse Q C z) (hu : Transverse Q U u)
    (hct : ∀ x w, Q.q x w ∈ C x → |u w| ≤ |z w| / 3)
    (hut : ∀ x w, Q.q x w ∈ U x → |z w| ≤ |u w| / 3) :
    ∃ B : PlanarDisk (L.centerLift hz hC) arc, B.chart = L.proj ∘ G := by
  obtain ⟨q,hq,hq'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(3) TX(3,M) := ⟨q,hq.continuous,hq'⟩
  obtain ⟨r,hr,hr',hs⟩ := L.lift_arc D h.smooth h.coordinates h.saturated
  obtain ⟨k,hk,hl⟩ := hu.abs_lower hU
  obtain ⟨R,hR,H,hH⟩ := h.center
  obtain ⟨ρ,hρ,hR',hρ',hh,he⟩ := choose_square h.coordinates hR hr hk
  refine ⟨⟨G 0,u,L.center_tilt hz hC hct,L.proj ∘ G,ρ,hρ,max H k⁻¹,
    le_max_of_le_right (inv_pos.mpr hk).le,?_,?_⟩,rfl⟩
  · intro t y hp
    exact Classical.choice (L.center_trace hz hC hH hR' (le_max_left _ _) hp
      (congrArg Prod.snd (he hp)))
  · intro t y hp
    apply Classical.choice
    obtain ⟨γ,hγ,hγ'⟩ := hs (t,y)
      (prod_mono (Icc_subset_Icc (neg_le_neg hρ') hρ') (Icc_subset_Icc (neg_le_neg hρ') hρ') hp)
    exact L.graph_trace D hk hr hr' hh (le_max_right _ _) hp.2 hl hut
      (he hp) hγ hγ'

set_option maxHeartbeats 1200000 in
theorem HasGraphDisks.immersed (h : HasGraphDisks μ Q C L.proj z u arc)
    (hC : InvariantTangentLine 3 f C)
    (hU : InvariantTangentLine 3 f U) (D : StrongArcs 3 f arc U)
    (hz : Transverse Q C z) (hu : Transverse Q U u)
    (hct : ∀ x w, Q.q x w ∈ C x → |u w| ≤ |z w| / 3)
    (hut : ∀ x w, Q.q x w ∈ U x → |z w| ≤ |u w| / 3) :
    HasImmersedDisks μ (L.centerLift hz hC) arc := by
  unfold HasGraphDisks at h
  refine h.mono ?_
  rintro x ⟨G,h0,hg⟩
  obtain ⟨B,hB⟩ := hg.planar hC hU D hz hu hct hut
  refine ⟨B,?_⟩
  rw [hB]
  exact ⟨h0,hg.measurable,L.graph_smooth hg.smooth,L.graph_injective hg.smooth hg.coordinates⟩

end
end LedrappierYoung.Vertical
