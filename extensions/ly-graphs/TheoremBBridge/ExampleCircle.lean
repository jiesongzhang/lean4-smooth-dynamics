import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.Linarith

/-!
# The smooth circle used in the two-rate example

Inverse branches of the quotient are compatible by translation. The
local lifts of smooth maps are used for the group law and the forcing.
-/

open Manifold Set Filter Topology
open scoped Topology Manifold ContDiff

namespace LedrappierYoung.CatModel
noncomputable section

local notation "R" => 𝓘(ℝ,ℝ)

def reduce : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _

theorem onto (y : UnitAddCircle) : ∃ t, reduce t = y :=
  QuotientAddGroup.mk_surjective y

def localBranch (v : ℝ) : OpenPartialHomeomorph ℝ UnitAddCircle :=
  AddCircle.openPartialHomeomorphCoe (1:ℝ) (v - 1/2)

theorem at_branch (v : ℝ) : v ∈ (localBranch v).source := by
  change v ∈ Ioo (v - 1/2) (v - 1/2 + 1)
  constructor <;> linarith

scoped instance circle : ChartedSpace ℝ UnitAddCircle where
  atlas := {e | ⇑e.symm = reduce}
  chartAt y := (localBranch (onto y).choose).symm
  mem_chart_source y := by
    have h := (localBranch (onto y).choose).map_source (at_branch _)
    change reduce (onto y).choose ∈ _ at h
    rw [(onto y).choose_spec] at h
    exact h
  chart_mem_atlas _ := rfl

theorem smooth_change {e : OpenPartialHomeomorph UnitAddCircle ℝ} {x : ℝ}
    (he : e ∈ atlas ℝ UnitAddCircle) (hx : reduce x ∈ e.source) :
    ContDiffAt ℝ ∞ (e ∘ reduce) x := by
  change ⇑e.symm = reduce at he
  have ht : x + (e (reduce x) - x) ∈ e.target := by
    rw [add_sub_cancel]
    exact e.map_source hx
  have hc : ContDiff ℝ ∞ (fun v : ℝ => v + (e (reduce x) - x)) :=
    contDiff_id.add contDiff_const
  apply hc.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ht)]
    with v hv
  have hu : reduce (e (reduce x)) = reduce x := by rw [← he] at hx ⊢; exact e.left_inv hx
  have h := e.right_inv hv
  rw [he, map_add, map_sub, hu, sub_self, add_zero] at h
  exact h

scoped instance : IsManifold R ∞ UnitAddCircle := by
  apply isManifold_of_contDiffOn
  intro f g hf hg v hv
  change ⇑f.symm = reduce at hf
  change ContDiffWithinAt ℝ ∞ (g ∘ f.symm) _ v
  have h : f.symm v ∈ g.source := hv.1.2
  rw [hf] at h ⊢
  exact (smooth_change hg h).contDiffWithinAt

theorem smooth_reduce : ContMDiff R R ∞ reduce := by
  intro v
  have hc : Continuous reduce := AddCircle.continuous_mk' (1:ℝ)
  refine contMDiffAt_iff.mpr ⟨hc.continuousAt, ?_⟩
  exact (smooth_change (chart_mem_atlas ℝ (reduce v)) (mem_chart_source ℝ _)).contDiffWithinAt

variable {E B Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace B] [TopologicalSpace Y] [ChartedSpace B Y]
    {I : ModelWithCorners ℝ E B} {x : Y} {p q : Y → UnitAddCircle}

theorem lift_at (hp : ContMDiffAt I R ∞ p x) :
    ∃ u : Y → ℝ, ContMDiffAt I R ∞ u x ∧ ∀ᶠ z in 𝓝 x, reduce (u z) = p z := by
  let e := chartAt ℝ (p x)
  refine ⟨e ∘ p, (contMDiffAt_extChartAt (I := R) (x := p x)).comp x hp, ?_⟩
  filter_upwards [hp.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds
    (mem_chart_source ℝ (p x)))] with z hz
  exact e.left_inv hz

theorem plus (hp : ContMDiffAt I R ∞ p x) (hq : ContMDiffAt I R ∞ q x) :
    ContMDiffAt I R ∞ (fun z => p z + q z) x := by
  obtain ⟨u, hu, he⟩ := lift_at hp
  obtain ⟨v, hv, hf⟩ := lift_at hq
  have ha : ContDiff ℝ ∞ (fun a : ℝ × ℝ => a.1 + a.2) := contDiff_fst.add contDiff_snd
  have h := (contMDiff_iff_contDiff.mpr ha _).comp x (hu.prodMk_space hv)
  apply ((smooth_reduce _).comp x h).congr_of_eventuallyEq
  filter_upwards [he, hf] with z hz hz'
  exact (congrArg₂ (· + ·) hz.symm hz'.symm).trans (map_add reduce _ _).symm

theorem minus (hp : ContMDiffAt I R ∞ p x) (hq : ContMDiffAt I R ∞ q x) :
    ContMDiffAt I R ∞ (fun z => p z - q z) x := by
  obtain ⟨u, hu, he⟩ := lift_at hp
  obtain ⟨v, hv, hf⟩ := lift_at hq
  have ha : ContDiff ℝ ∞ (fun a : ℝ × ℝ => a.1 - a.2) := contDiff_fst.sub contDiff_snd
  have h := (contMDiff_iff_contDiff.mpr ha _).comp x (hu.prodMk_space hv)
  apply ((smooth_reduce _).comp x h).congr_of_eventuallyEq
  filter_upwards [he, hf] with z hz hz'
  exact (congrArg₂ (· - ·) hz.symm hz'.symm).trans (map_sub reduce _ _).symm

end
end LedrappierYoung.CatModel
