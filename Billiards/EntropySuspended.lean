module

public import Billiards.EntropyAction
public import Billiards.EntropyMatching

/-!
# The canonical suspension of the closed collision set

Use the geometric flight time as roof. The compact metric suspension
carries a continuous real flow, its section is a copy of the collision
set, and the first return is the collision map.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

namespace FlightBase

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : X → X} {K : Set X} (R : FlightBase F K)

/-- Initial phase, with elapsed flight time zero. -/
def basePoint (x : K) : R.band :=
  ⟨R.chart x.val 0, x.val, x.property, 0, ⟨le_rfl, (R.positive x.property).le⟩, rfl⟩

theorem basePoint_val (x : K) : (R.basePoint x).val = (0,0,x.val,0) := by
  change R.chart x.val 0 = _
  rw [R.chart_wrap x.property ⟨le_rfl, (R.positive x.property).le⟩, R.start]

theorem base_injective : Function.Injective R.basePoint := by
  intro x y h
  have eq := congrArg Subtype.val h
  rw [R.basePoint_val, R.basePoint_val] at eq
  exact Subtype.ext (congrArg (fun z : Ambient X => z.2.2.1) eq)

theorem base_continuous : Continuous R.basePoint := by
  have h : Continuous (fun x : K => (R.basePoint x).val) := by
    simp only [R.basePoint_val]
    fun_prop
  exact h.subtype_mk _

theorem flow_base (x : K) (t : ℝ) :
    (R.flow t (R.basePoint x)).val = R.chart x.val t := by
  change R.shift t (R.chart x.val 0) = _
  rw [R.shift_chart x.property, zero_add]

theorem first_return (x : K) :
    R.flow (R.roof x.val) (R.basePoint x) = R.basePoint ⟨F x.val, R.invariant x.property⟩ ∧
      ∀ t : ℝ, 0 < t → t < R.roof x.val → R.flow t (R.basePoint x) ∉ Set.range R.basePoint := by
  constructor
  · apply Subtype.ext
    rw [R.flow_base]
    change R.chart x.val (R.roof x.val) = R.chart (F x.val) 0
    simpa only [add_zero] using R.chart_glue x.property 0
  · rintro t ht h ⟨y, eq⟩
    have hit := congrArg Subtype.val eq.symm
    rw [R.flow_base, R.chart_wrap x.property ⟨ht.le, h.le⟩] at hit
    change R.wrap x.val t = R.chart y.val 0 at hit
    rw [R.chart_wrap y.property ⟨le_rfl, (R.positive y.property).le⟩] at hit
    have tie := R.wrap_injective x.property y.property ⟨ht.le, h⟩
      ⟨le_rfl, R.positive y.property⟩ hit
    exact ht.ne' tie.2

theorem every_phase (z : R.band) :
    ∃ x : K, ∃ t ∈ Set.Ico 0 (R.roof x.val), R.flow t (R.basePoint x) = z := by
  obtain ⟨z, y, hy, u, _, rfl⟩ := z
  obtain ⟨x, hx, t, ht, he, _⟩ := R.reduce hy u
  refine ⟨⟨x,hx⟩, t, ht, Subtype.ext ?_⟩
  rw [R.flow_base]
  change R.chart x t = R.chart y u
  rw [R.chart_wrap hx ⟨ht.1, ht.2.le⟩, he]

end FlightBase

namespace BeamChain

open Billiards.Restart Billiards.Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  {Q A : Type} {T : Table Q A} {δ : ℝ} {blank : A} {f : Frame E}
  (S : BeamChain T δ blank f) {O : Oval E}

/-- The base map, roof and inverse needed for the genuine suspension. -/
def suspended (H : Installed S.sides O) (routing : S.Routing) :
    FlightBase O.collision (closure S.visited) := by
  have h := routing.mirrors H
  have k := (S.realization h.traces).compact
  have sub := h.subset_phases
  have hc := h.continuous
  have hb := S.chord_bounds h.traces hc
  have he := (S.data h.traces).invariant_both k hc
  rw [coded_eq H routing] at k sub hc hb he
  exact ⟨k, Set.mapsTo_iff_image_subset.mpr he.le, hc,
    inverseOfCompact k hc he (O.injective.mono sub),
    flightTime O.collision, flight_cont hc, fun x hx => (hb x hx).1, fun x hx => (hb x hx).2⟩

end BeamChain
end Billiards.Entropy
