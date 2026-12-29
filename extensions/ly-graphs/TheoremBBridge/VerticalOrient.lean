import TheoremBBridge.VerticalPlanar
import TheoremBBridge.SlopeObservation

/-!
# Orienting a transverse line by a linear height

A continuous invariant line need only admit local continuous generators.
A fixed transverse height singles out one unit generator on the whole
base and the antipodal observation forgets this orientation.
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
open RenormalisationCLT.Pesin InvariantGraphs InvariantGraphs.CenterArc
open LedrappierYoung.StrongArc

variable {M V : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : ℝ} {f : C1PlusHolderDiffeo I(3) M α}
    {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {Q : SmoothFrame 3 M V} {z : V →L[ℝ] ℝ}

/-- A vector in the frame representation of the line has nonzero height. -/
def Transverse (Q : SmoothFrame 3 M V) (C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
    (z : V →L[ℝ] ℝ) : Prop :=
  ∀ x : M, ∀ w : V, Q.q x w ∈ C x → w ≠ 0 → z w ≠ 0

namespace Transverse

variable (hz : Transverse Q C z) (h : InvariantTangentLine 3 f C)

include hz in
private theorem positive_unit {x : M} {v : V} (hv : Q.q x v ∈ C x) (hn : v ≠ 0) :
    let w := (z v)⁻¹ • v
    let u := ‖w‖⁻¹ • w
    ‖u‖ = 1 ∧ Q.q x u ∈ C x ∧ 0 < z u := by
  intro w u
  have hne := hz x v hv hn
  have hzw : z w = 1 := by unfold w; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne]
  have hw : w ≠ 0 := fun he => by rw [he,map_zero] at hzw; exact zero_ne_one hzw
  have hp := norm_pos_iff.mpr hw
  refine ⟨?_, ?_, ?_⟩
  · rw [show u = ‖w‖⁻¹ • w from rfl,norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hp, inv_mul_cancel₀ hp.ne']
  · unfold u w
    rw [map_smul, map_smul]
    exact (C x).smul_mem _ ((C x).smul_mem _ hv)
  · unfold u
    rw [map_smul, smul_eq_mul, hzw, mul_one]
    exact inv_pos.mpr hp

include hz h in
theorem exists_unit (x : M) : ∃ w : V, ‖w‖ = 1 ∧ Q.q x w ∈ C x ∧ 0 < z w := by
  obtain ⟨v,hv,hm⟩ := Q.exists_unit h x
  exact ⟨_, hz.positive_unit hm (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero))⟩

def unit (x : M) : V := (hz.exists_unit h x).choose

theorem unit_spec (x : M) :
    ‖hz.unit h x‖ = 1 ∧ Q.q x (hz.unit h x) ∈ C x ∧ 0 < z (hz.unit h x) :=
  (hz.exists_unit h x).choose_spec

theorem observation (x : M) : Q.observation h x = antipodes (hz.unit h x) :=
  (Q.observation_eq_iff h x _).mpr ⟨(hz.unit_spec h x).1,(hz.unit_spec h x).2.1⟩

theorem unit_unique {x : M} {u : V}
    (hu : ‖u‖ = 1 ∧ Q.q x u ∈ C x ∧ 0 < z u) : hz.unit h x = u := by
  have hm : u ∈ Q.observation h x := by
    rw [(Q.observation_eq_iff h x u).mpr ⟨hu.1, hu.2.1⟩]
    exact mem_antipodes.mpr (.inl rfl)
  rw [hz.observation h x] at hm
  rcases mem_antipodes.mp hm with he | he
  · exact he.symm
  · have hp := hu.2.2
    rw [he,map_neg] at hp
    linarith [(hz.unit_spec h x).2.2]

set_option maxHeartbeats 1000000 in
theorem continuous : Continuous (hz.unit h) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨a, ha, he⟩ := h.local_span x
  let v : M → V := fun y => (Q.q y).symm (a y)
  have hv : ContinuousAt v x := Q.inverse_smooth.continuous.continuousAt.comp ha
  have hh : ∀ᶠ y in 𝓝 x, Q.q y (v y) ∈ C y ∧ v y ≠ 0 := by
    filter_upwards [he] with y hy
    unfold v
    rw [LinearIsometryEquiv.apply_symm_apply,hy.2]
    exact ⟨Submodule.mem_span_singleton_self _,(Q.q y).symm.map_ne_zero_iff.mpr hy.1⟩
  have hvx := hh.self_of_nhds
  have hn := hz x _ hvx.1 hvx.2
  have hw := ((z.continuous.continuousAt.comp hv).inv₀ hn).smul hv
  have hw' := norm_ne_zero_iff.mpr (smul_ne_zero (inv_ne_zero hn) hvx.2)
  apply ((hw.norm.inv₀ hw').smul hw).congr_of_eventuallyEq
  filter_upwards [hh] with y hy
  exact hz.unit_unique h (hz.positive_unit hy.1 hy.2)

end Transverse

end
end LedrappierYoung.Vertical
