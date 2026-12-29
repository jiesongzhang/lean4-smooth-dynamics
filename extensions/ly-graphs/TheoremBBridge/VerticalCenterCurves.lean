import TheoremBBridge.VerticalGraphTrace

/-!
# Center curves in covering coordinates

State the geometric data using the actual tangent line and a graph of
the two linear coordinates. The height identity forces each tangent
velocity to be nonzero. It can then be expressed in the canonical frame.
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




variable {u : V →L[ℝ] ℝ} {G : ℝ × ℝ → V} {R H : ℝ}

/-- Center curves parametrized by height, with a common curvature bound.
Only the conditions on the given open interval are used. -/
def CenterCurves (Q : SmoothFrame 3 M V) (C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
    (proj : V → M) (z u : V →L[ℝ] ℝ) (G : ℝ × ℝ → V) (R H : ℝ) : Prop :=
  ∀ p ∈ square R, ∃ γ : ℝ → V, ContDiff ℝ 2 γ ∧ γ p.1 = G p ∧
    ∀ s ∈ Ioo (-2*R) (2*R),
      z (γ s - G 0) = s ∧ G (s,u (γ s - G 0)) = γ s ∧
      Q.q (proj (γ s)) (deriv γ s) ∈ C (proj (γ s)) ∧ ‖deriv (deriv γ) s‖ ≤ H

namespace FlatLift

variable [FiniteDimensional ℝ V] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (L : FlatLift Q f z) (hz : Transverse Q C z) (hC : InvariantTangentLine 3 f C)

theorem center_tilt (h : ∀ x w, Q.q x w ∈ C x → |u w| ≤ |z w| / 3) (x : M) :
    |(L.centerLift hz hC).slope u x| ≤ 1/3 := by
  have hs := hz.unit_spec hC x
  change |u (hz.unit hC x) / z (hz.unit hC x)| ≤ 1/3
  rw [abs_div,div_le_iff₀ (abs_pos.mpr hs.2.2.ne')]
  exact (h x _ hs.2.1).trans_eq (by ring)

set_option maxHeartbeats 1400000 in
theorem center_trace (h : CenterCurves Q C L.proj z u G R H)
    {t y ρ K : ℝ} (hr : ρ ≤ R) (hk : H ≤ K) (hp : (t,y) ∈ square ρ)
    (hc : u (G (t,y) - G 0) = y) :
    Nonempty (CenterTrace (L.centerLift hz hC) u (G 0) (L.proj ∘ G) ρ K t y) := by
  have hsub : square ρ ⊆ square R :=
    prod_mono (Icc_subset_Icc (neg_le_neg hr) hr) (Icc_subset_Icc (neg_le_neg hr) hr)
  obtain ⟨γ,hγ,h0,he⟩ := h _ (hsub hp)
  have hi : Ioo (-2*ρ) (2*ρ) ⊆ Ioo (-2*R) (2*R) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  change γ t = G (t,y) at h0
  refine ⟨⟨γ,hγ, by rw [h0,hc], fun s hs => (he s (hi hs)).1, ?_, ?_,
    fun s hs => (he s (hi hs)).2.2.2.trans hk⟩⟩
  · intro s hs
    exact congrArg L.proj (he s (hi hs)).2.1.symm
  intro s hs
  have hm := (he s (hi hs)).2.2.1
  have hn : deriv γ s ≠ 0 := by
    have hd := z.hasFDerivAt.comp_hasDerivAt s
      (((hγ.differentiable (by decide)) s).hasDerivAt.sub_const (G 0))
    have he' : (⇑z ∘ (fun a => γ a - G 0)) =ᶠ[𝓝 s] id :=
      (isOpen_Ioo.eventually_mem (hi hs)).mono (fun a ha => (he a ha).1)
    have h₁ : z (deriv γ s) = 1 :=
      (hd.congr_of_eventuallyEq he'.symm).unique (hasDerivAt_id _)
    intro h₂
    rw [h₂,map_zero] at h₁
    exact zero_ne_one h₁
  have hu := hz.unit_spec hC (L.proj (γ s))
  rw [hC.span hu.2.1 ((Q.q _).map_ne_zero_iff.mpr
    (norm_ne_zero_iff.mp (hu.1.trans_ne one_ne_zero)))] at hm
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hm
  rw [← map_smul] at hb
  have hv := (Q.q _).injective hb
  exact ⟨b,fun he' => hn (by rw [← hv,he',zero_smul]),hv.symm⟩

end FlatLift
end
end LedrappierYoung.Vertical
