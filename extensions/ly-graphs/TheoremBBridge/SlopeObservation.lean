import TheoremBBridge.SlopeDirection

/-!
# The unoriented observation intrinsic to one tangent line

The observable is attached to the line in the fixed trivialization
before constructing a simultaneous moving frame. Its values are
nonempty compact subsets of the unit sphere.
-/

open Set Filter MeasureTheory Manifold Bundle InvariantGraphs TopologicalSpace
open InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open InvariantGraphs.DOscillation RenormalisationCLT.Pesin
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {M W : Type} [MetricSpace M] [ChartedSpace V(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {α : ℝ} {f : C1PlusHolderDiffeo I(3) M α}

noncomputable section

namespace SmoothFrame

variable (Q : SmoothFrame 3 M W) {C : ∀ y : M, Submodule ℝ (TangentSpace I(3) y)}
    (h : InvariantTangentLine 3 f C)

theorem exists_unit (h' : InvariantTangentLine 3 f C) (x : M) :
    ∃ w : W, ‖w‖ = 1 ∧ Q.q x w ∈ C x := by
  obtain ⟨v,hv,hn⟩ := h'.nontrivial x
  refine ⟨‖v‖⁻¹ • (Q.q x).symm v, ?_, ?_⟩
  · rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · rw [map_smul, LinearIsometryEquiv.apply_symm_apply]
    exact (C x).smul_mem _ hv

def observation (x : M) : NonemptyCompacts W := antipodes (Q.exists_unit h x).choose

theorem observation_of_generator (x : M) {v : TangentSpace I(3) x}
    (hv : v ∈ C x) (hn : v ≠ 0) :
    Q.observation h x = antipodes (‖(Q.q x).symm v‖⁻¹ • (Q.q x).symm v) := by
  let w := (Q.exists_unit h x).choose
  have hw : ‖w‖ = 1 := (Q.exists_unit h x).choose_spec.1
  have he : Q.q x w ≠ 0 := norm_ne_zero_iff.mp
    (((Q.q x).norm_map w).trans_ne (hw.trans_ne one_ne_zero))
  rw [h.span (Q.exists_unit h x).choose_spec.2 he] at hv
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have ha : a ≠ 0 := fun hz => hn (by rw [hz, zero_smul])
  change antipodes w = antipodes (‖(Q.q x).symm (a • Q.q x w)‖⁻¹ •
    (Q.q x).symm (a • Q.q x w))
  rw [map_smul, LinearIsometryEquiv.symm_apply_apply, norm_smul, hw, mul_one,
      Real.norm_eq_abs, smul_smul]
  rcases le_total 0 a with ha' | ha'
  · rw [abs_of_nonneg ha', inv_mul_cancel₀ ha, one_smul]
  · rw [abs_of_nonpos ha', inv_neg, neg_mul, inv_mul_cancel₀ ha, neg_one_smul, antipodes_neg]

theorem observation_eq_iff (x : M) (w : W) :
    Q.observation h x = antipodes w ↔ ‖w‖ = 1 ∧ Q.q x w ∈ C x := by
  constructor
  · intro he
    have hm : w ∈ Q.observation h x := by rw [he]; exact mem_antipodes.mpr (.inl rfl)
    obtain ⟨hu,hv⟩ := (Q.exists_unit h x).choose_spec
    rcases mem_antipodes.mp hm with rfl | rfl
    · exact ⟨hu,hv⟩
    · rw [norm_neg, map_neg]
      exact ⟨hu,(C x).neg_mem hv⟩
  · rintro ⟨hu,hv⟩
    have hn := norm_ne_zero_iff.mp (((Q.q x).norm_map w).trans_ne (hu.trans_ne one_ne_zero))
    rw [Q.observation_of_generator h x hv hn, LinearIsometryEquiv.symm_apply_apply,
      hu,inv_one,one_smul]
set_option maxHeartbeats 600000 in
theorem continuous_observation : Continuous (Q.observation h) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨v, hv, hs⟩ := h.local_span x
  let w : M → W := fun y => (Q.q y).symm (v y)
  have hw : ContinuousAt w x :=
    Q.inverse_smooth.continuous.continuousAt.comp
      (f := fun y => (⟨y, v y⟩ : TangentBundle I(3) M)) hv
  have hn : ‖w x‖ ≠ 0 := norm_ne_zero_iff.mpr
    ((map_ne_zero_iff _ (Q.q x).symm.injective).mpr hs.self_of_nhds.1)
  have hu := (hw.norm.inv₀ hn).smul hw
  apply (continuous_antipodes.continuousAt.comp hu).congr_of_eventuallyEq
  filter_upwards [hs] with y hy
  refine Q.observation_of_generator h y ?_ hy.1
  rw [hy.2]
  exact Submodule.mem_span_singleton_self _

end SmoothFrame

theorem LineFrame.direction_eq {Q : SmoothFrame 3 M W}
    {E : M → H ≃L[ℝ] W} {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    (P : LineFrame Q f E L) :
    direction E = Q.observation (P.lines 1) :=
  funext fun x => ((Q.observation_eq_iff _ _ _).mpr ⟨P.unit x _,P.aligned x _⟩).symm

end

end LedrappierYoung.StrongArc
