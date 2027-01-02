module

public import Billiards.EntropyFlights
public import Billiards.EntropySuspension
public import Billiards.EntropyInvariance

/-! # The continuous-time collision suspension

A flow can realize the collision section in an arbitrary metric space.
It is enough that the section be continuous on the collision closure
and that flowing for the length of one chord reaches the next section
point. The entropy argument therefore applies also to continuous factors
of the suspension.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

namespace RoofData

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  {F : X → X} {K : Set X} {G : Y → Y}
  (R : RoofData F K G)

theorem compact_region (hc : IsCompact K) : IsCompact R.region := by
  let A := K ×ˢ Set.Icc (0:ℝ) R.upper
  let B : Set (X × ℝ) := {z ∈ A | z.2 ≤ R.roof z.1}
  have ca : IsCompact A := hc.prod isCompact_Icc
  have ht : ContinuousOn (fun z : X × ℝ => R.roof z.1) A :=
    R.time_cont.comp continuous_fst.continuousOn (fun _ hx => hx.1)
  have cb : IsCompact B := ca.of_isClosed_subset
    (ca.isClosed.isClosed_le continuous_snd.continuousOn ht) (fun _ hz => hz.1)
  have sub : B ⊆ K ×ˢ Set.Icc (-1:ℝ) (R.upper + 1) := by
    intro z hz
    exact ⟨hz.1.1, by linarith [hz.1.2.1], by linarith [hz.1.2.2]⟩
  have eq : R.region = (fun z : X × ℝ => R.chart z.1 z.2) '' B := by
    ext y
    constructor
    · rintro ⟨x, hx, t, ht, rfl⟩
      exact ⟨(x,t), ⟨⟨hx, ht.1, ht.2.trans (R.hi _ hx)⟩, ht.2⟩, rfl⟩
    · rintro ⟨⟨x,t⟩, h, rfl⟩
      exact ⟨x, h.1.1, t, ⟨h.1.2.1, h.2⟩, rfl⟩
  rw [eq]
  exact cb.image_of_continuousOn (R.chart_cont.mono sub)

theorem chart_nonneg {x : X} (hx : x ∈ K) (t : ℝ) (ht : 0 ≤ t) :
    R.chart x t ∈ R.region := by
  obtain ⟨m, hm⟩ := exists_nat_gt (t / R.lower)
  obtain ⟨i, _, h₁, h₂⟩ := R.in_flight x t ht
    (((div_lt_iff₀ R.positive).mp hm).trans_le (R.elapsed_lower hx m))
  rw [R.elapsed_succ] at h₂
  exact ⟨F^[i] x, R.invariant.iterate i hx, t - R.elapsed x i,
    ⟨by linarith, by linarith⟩, R.chart_shift hx _ i⟩

theorem chart_mem (onto : Set.SurjOn F K K) {x : X} (hx : x ∈ K) (t : ℝ) :
    R.chart x t ∈ R.region := by
  obtain ⟨m, hm⟩ := exists_nat_gt (-t / R.lower)
  obtain ⟨z, hz, eq⟩ := (onto.iterate m) hx
  have reach := ((div_lt_iff₀ R.positive).mp hm).trans_le (R.elapsed_lower hz m)
  have shift := R.chart_shift hz (t + R.elapsed z m) m
  rw [add_sub_cancel_right, eq] at shift
  rw [← shift]
  exact R.chart_nonneg hz _ (by linarith)

end RoofData

variable {E Y : Type*} [NormedAddCommGroup E] [MetricSpace Y]
  {F : E × E → E × E} {K : Set (E × E)}
  (φ : Flow ℝ Y) (sectionMap : E × E → Y)

/-- A section preserved by passage to the next collision, modeled in a flow. -/
structure FlowSection (F : E × E → E × E) (K : Set (E × E)) : Prop where
  continuous : ContinuousOn sectionMap K
  returns : ∀ x ∈ K, φ (flightTime F x) (sectionMap x) = sectionMap (F x)

/-- The points of the flow swept out by the collision section. -/
def swept (F : E × E → E × E) (K : Set (E × E)) : Set Y :=
  {y | ∃ x ∈ K, ∃ t ∈ Set.Icc 0 (flightTime F x), y = φ t (sectionMap x)}

namespace FlowSection

variable {φ sectionMap} (H : FlowSection φ sectionMap F K)

/-- Use the chord length as the roof. The chart is given by the actual flow. -/
def roofData (inv : Set.MapsTo F K K) (hc : ContinuousOn F K)
    (bounds : ∀ x ∈ K, (1:ℝ)/2 ≤ flightTime F x ∧ flightTime F x ≤ 4) :
    RoofData F K (φ 1) where
  invariant := inv
  roof := flightTime F
  lower := 1 / 2
  upper := 4
  positive := by norm_num
  lo x hx := (bounds x hx).1
  hi x hx := (bounds x hx).2
  chart x t := φ t (sectionMap x)
  step x _ t := by rw [add_comm, φ.map_add]
  glue x hx t := by rw [add_comm, φ.map_add, H.returns x hx]
  time_cont := flight_cont hc
  chart_cont := by
    have hs : ContinuousOn (fun z : (E × E) × ℝ => sectionMap z.1)
        (K ×ˢ Set.Icc (-1:ℝ) (4+1)) :=
      H.continuous.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    exact φ.cont'.comp_continuousOn (continuous_snd.continuousOn.prodMk hs)

include H in
theorem suspension (hc : ContinuousOn F K) (compact : IsCompact K) (image : F '' K = K)
    (bounds : ∀ x ∈ K, (1:ℝ)/2 ≤ flightTime F x ∧ flightTime F x ≤ 4)
    (hne : K.Nonempty) (records : CubeBound F K) :
    IsCompact (swept φ sectionMap F K) ∧ IsInvariant φ (swept φ sectionMap F K) ∧
    Dynamics.coverEntropy (φ 1) (swept φ sectionMap F K) = 0 := by
  have inv : Set.MapsTo F K K := Set.mapsTo_iff_image_subset.mpr image.le
  have onto : Set.SurjOn F K K := image.ge
  let R := H.roofData inv hc bounds
  refine ⟨R.compact_region compact, ?_, R.zero_entropy compact hne records⟩
  rintro s y ⟨x, hx, t, _, rfl⟩
  rw [← φ.map_add]
  exact R.chart_mem onto hx _

end FlowSection
end Billiards.Entropy
