module

public import Billiards.EntropyShift

/-! # The continuous real flow on the compact metric suspension -/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open scoped Topology

theorem SmallRates.restrict {Y : Type*} [MetricSpace Y] {T : Y → Y} {S : Set Y}
    (H : SmallRates T S) {g : S → S} (step : ∀ z : S, (g z).val = T z.val) :
    SmallRates g Set.univ := by
  have it (n : ℕ) (z : S) : (g^[n] z).val = T^[n] z.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step, ih]
  intro ε hε r hr
  obtain ⟨n, b, hn, ⟨tag, near⟩, small⟩ := H ε hε r hr
  refine ⟨n, b, hn, ⟨fun z => tag z.val, ?_⟩, small⟩
  intro z w eq i hi
  change dist (g^[i] z.val).val (g^[i] w.val).val < ε
  rw [it, it]
  exact near _ _ eq i hi

namespace FlightBase

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : X → X} {K : Set X} (R : FlightBase F K)

def patch : Set (X × ℝ) := {z | z.1 ∈ K ∧ z.2 ∈ Set.Icc 0 (R.roof z.1)}

omit [NormedSpace ℝ X] in
theorem compact_patch : IsCompact R.patch := by
  let A := K ×ˢ Set.Icc (0:ℝ) 4
  have ha : IsCompact A := R.compact.prod isCompact_Icc
  have hc : ContinuousOn (fun z : X × ℝ => R.roof z.1) A :=
    R.roof_cont.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have eq : R.patch = {z ∈ A | z.2 ≤ R.roof z.1} := by
    ext z
    exact ⟨fun hz => ⟨⟨hz.1, hz.2.1, hz.2.2.trans (R.hi _ hz.1)⟩, hz.2.2⟩,
      fun hz => ⟨hz.1.1, hz.1.2.1, hz.2⟩⟩
  rw [eq]
  exact ha.of_isClosed_subset (ha.isClosed.isClosed_le continuous_snd.continuousOn hc)
    (fun _ hz => hz.1)

theorem chart_image : (fun z : X × ℝ => R.chart z.1 z.2) '' R.patch = R.band := by
  ext z
  constructor
  · rintro ⟨⟨x,t⟩, h, rfl⟩
    exact ⟨x, h.1, t, h.2, rfl⟩
  · rintro ⟨x, hx, t, ht, rfl⟩
    exact ⟨(x,t), ⟨hx, ht⟩, rfl⟩

theorem shift_strip (M : ℝ) :
    ContinuousOn (fun z : ℝ × Ambient X => R.shift z.1 z.2)
      (Set.Icc (-M) M ×ˢ R.band) := by
  let A := Set.Icc (-M) M ×ˢ R.patch
  let p := fun z : ℝ × X × ℝ => z.2.1
  let t := fun z : ℝ × X × ℝ => z.2.2
  let q := fun z : ℝ × X × ℝ => (z.1, R.chart (p z) (t z))
  have image : q '' A = Set.Icc (-M) M ×ˢ R.band := by
    rw [← R.chart_image]
    ext z
    constructor
    · rintro ⟨⟨s, x, u⟩, hz, rfl⟩
      exact ⟨hz.1, (x,u), hz.2, rfl⟩
    · rintro ⟨hs, ⟨x,u⟩, hu, he⟩
      exact ⟨(z.1,x,u), ⟨hs, hu⟩, Prod.ext rfl he⟩
  have ca : IsCompact A := isCompact_Icc.prod R.compact_patch
  have cp : ContinuousOn p A := (continuous_fst.comp continuous_snd).continuousOn
  have ct : ContinuousOn t A := (continuous_snd.comp continuous_snd).continuousOn
  have hm : Set.MapsTo p A K := fun _ hz => hz.2.1
  have bound (z) (hz : z ∈ A) : t z ∈ Set.Icc (0:ℝ) 4 :=
    ⟨hz.2.2.1, hz.2.2.2.trans (R.hi _ (hm hz))⟩
  have cq : ContinuousOn q A :=
    continuous_fst.continuousOn.prodMk (R.cont_chart cp hm ct bound)
  rw [← image]
  apply continuousOn_compact_image ca cq
  have bounds (z) (hz : z ∈ A) : t z + z.1 ∈ Set.Icc (-M) (4+M) :=
    ⟨hz.1.1.trans (le_add_of_nonneg_left (bound z hz).1), add_le_add (bound z hz).2 hz.1.2⟩
  exact (R.cont_chart cp hm (ct.add continuous_fst.continuousOn) bounds).congr
    (fun z hz => R.shift_chart (hm hz) (t z) z.1)

theorem shift_continuous :
    Continuous (fun z : ℝ × R.band => R.shift z.1 z.2.val) := by
  rw [continuous_iff_continuousAt]
  intro w
  let M := |w.1| + 1
  have inside : w.1 ∈ Set.Ioo (-M) M := by
    unfold M
    exact ⟨by linarith [neg_le_abs w.1], by linarith [le_abs_self w.1]⟩
  let A := {z : ℝ × R.band | z.1 ∈ Set.Icc (-M) M}
  have ha : A ∈ 𝓝 w := continuous_fst.continuousAt.preimage_mem_nhds
    (Icc_mem_nhds inside.1 inside.2)
  have hc : Continuous (fun z : ℝ × R.band => (z.1, z.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hm : Set.MapsTo (fun z : ℝ × R.band => (z.1,z.2.val)) A (Set.Icc (-M) M ×ˢ R.band) :=
    fun z hz => ⟨hz, z.2.property⟩
  exact ((R.shift_strip M).comp hc.continuousOn hm).continuousAt ha

/-- The flow takes values in the compact metric suspension itself. -/
def flow : Flow ℝ R.band where
  toFun s z := ⟨R.shift s z.val, R.shift_mem s z.property⟩
  cont' := R.shift_continuous.subtype_mk _
  map_add' s t z := by
    apply Subtype.ext
    change R.shift (s+t) z.val = R.shift s (R.shift t z.val)
    obtain ⟨z, x, hx, u, _, rfl⟩ := z
    change R.shift (s+t) (R.chart x u) = R.shift s (R.shift t (R.chart x u))
    rw [R.shift_chart hx, R.shift_chart hx, R.shift_chart hx, add_assoc, add_comm t s]
  map_zero' z := by
    apply Subtype.ext
    change R.shift 0 z.val = z.val
    obtain ⟨z, x, hx, u, _, rfl⟩ := z
    change R.shift 0 (R.chart x u) = R.chart x u
    rw [R.shift_chart hx, add_zero]

theorem flow_entropy (hne : K.Nonempty) (H : CubeBound F K) :
    Dynamics.coverEntropy (R.flow 1) Set.univ = 0 := by
  have rates := R.asRoof.small_rates R.compact hne H
  have rel : ∀ z : R.band, (R.flow 1 z).val = R.shift 1 z.val := fun _ => rfl
  obtain ⟨z, hz⟩ := R.asRoof.nonempty hne
  exact (rates.restrict rel).zero_entropy ⟨⟨z,hz⟩, Set.mem_univ _⟩ (fun _ _ => Set.mem_univ _)

end FlightBase
end Billiards.Entropy
