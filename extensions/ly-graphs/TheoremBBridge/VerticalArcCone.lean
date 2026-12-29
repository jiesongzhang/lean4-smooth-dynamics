import TheoremBBridge.VerticalLiftedArc

/-!
# Uniform transverse coordinate for lifted strong arcs

The cone hypotheses are expressed on the two tangent lines in the
frame. No generator of either line needs to be supplied.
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




variable [CompactSpace M]
    {u : V →L[ℝ] ℝ}

theorem Transverse.abs_lower (hu : Transverse Q U u) (h : InvariantTangentLine 3 f U) :
    ∃ k > (0:ℝ), ∀ x w, ‖w‖ = 1 → Q.q x w ∈ U x → k ≤ |u w| := by
  obtain ⟨K,hK,hk⟩ := CenterArc.uniform_cone (z := u) (hu.continuous h)
    (fun x => (hu.unit_spec h x).2.2.ne')
  refine ⟨K⁻¹,inv_pos.mpr hK,fun x w hw hm => ?_⟩
  have hmem : w ∈ Q.observation h x := by
    rw [(Q.observation_eq_iff h x w).mpr ⟨hw,hm⟩]
    exact mem_antipodes.mpr (.inl rfl)
  rw [hu.observation h x] at hmem
  have he : |u w| = |u (hu.unit h x)| := by
    rcases mem_antipodes.mp hmem with he | he
    · rw [he]
    · rw [he,map_neg,abs_neg]
  rw [he,inv_le_iff_one_le_mul₀' hK]
  exact hk x

namespace FlatLift

open DiskContraction

variable (L : FlatLift Q f z)

omit [CompactSpace M] in
theorem arc_cone (D : StrongArcs 3 f arc U)
    {k r : ℝ} (hk : ∀ x w, ‖w‖ = 1 → Q.q x w ∈ U x → k ≤ |u w|)
    (ht : ∀ x w, Q.q x w ∈ U x → |z w| ≤ |u w| / 3)
    {x : M} {γ : ℝ → V} {s : ℝ} (hr : r ≤ D.r) (hs : s ∈ Ioo (-r) r)
    (he : ∀ t ∈ Ioo (-r) r, L.proj (γ t) = arc x t)
    (hd : DifferentiableAt ℝ γ s) :
    k ≤ |u (deriv γ s)| ∧ |z (deriv γ s)| ≤ |u (deriv γ s)| / 3 := by
  have he' : L.proj ∘ γ =ᶠ[𝓝 s] arc x :=
    (isOpen_Ioo.eventually_mem hs).mono (fun t ht' => he t ht')
  have hv : deriv γ s = vel Q (arc x) s := (vel_proj L hd).symm.trans (vel_congr he')
  have hb := (abs_lt.mpr hs).le.trans hr
  have hm : Q.q (arc x s) (vel Q (arc x) s) ∈ U (arc x s) := by
    rw [vel,LinearIsometryEquiv.apply_symm_apply]
    exact D.tangent _ _ hb
  rw [hv]
  exact ⟨hk _ _ (((Q.q _).symm.norm_map _).trans (D.speed x _ hb)) hm,ht _ _ hm⟩

end FlatLift
end
end LedrappierYoung.Vertical
