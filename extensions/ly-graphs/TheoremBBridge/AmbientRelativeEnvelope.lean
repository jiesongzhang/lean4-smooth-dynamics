import TheoremBBridge.AmbientRelativeBase
import TheoremBBridge.AmbientRelativeTransfer

/-!
# Restricting to uniform bounds for observed words
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting

local notation "V(" m ")" => EuclideanSpace ℝ (Fin m)

variable {Y X : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {F : Y ≃ Y} {T : X ≃ X} {π : Y → X} {C χ ψ d e a b u v : ℝ}
    {L J K : ℝ≥0} {S : Set Y} {E : Set X} {m : ℕ}
    {p q : Block X} {P Q : Block Y} {f : Y → V(m)}


omit [CompactSpace X] [BorelSpace X] in
private theorem near_seen (x : X) {r : ℝ}
    (hx : ∀ z ∈ E, μ.real (seen E p r z) * μ.real (seen E q r z) ≤ b)
    (hb : 0 ≤ b) :
    μ.real (seen E p (r/2) x) * μ.real (seen E q (r/2) x) ≤ b := by
  rcases (seen E p (r/2) x).eq_empty_or_nonempty with h|⟨_,z,hz,hd,_⟩
  · simpa only [h, measureReal_empty,zero_mul] using hb
  have h (w : Block X) : seen E w (r/2) x ⊆ seen E w r z := by
    rintro y ⟨v,hv,hv',he⟩
    exact ⟨v,hv,by linarith only [dist_triangle_right v z x,hd,hv'],he⟩
  exact (mul_le_mul (measureReal_mono (h p)) (measureReal_mono (h q))
    measureReal_nonneg measureReal_nonneg).trans (hx z hz)

omit [CompactSpace X] [CompactSpace Y] [BorelSpace Y] [MetricSpace Y]
    [IsProbabilityMeasure ν] in
theorem uniform_seen {p q : ℕ → Block X} {r b : ℕ → ℝ} (hE : MeasurableSet E)
    (hp : MeasurePreserving π ν μ) (hs : 0 < ν S) (hse : MapsTo π S E)
    (hb : ∀ n, 0 ≤ b n)
    (h : ∀ᵐ x ∂μ, x ∈ E → ∀ᶠ n in atTop,
      μ.real (seen E (p n) (r n) x) * μ.real (seen E (q n) (r n) x) ≤ b n) :
    ∃ D ⊆ E, MeasurableSet D ∧ 0 < ν (S ∩ π ⁻¹' D) ∧ ∀ᶠ n in atTop, ∀ x,
      μ.real (seen D (p n) (r n/2) x) * μ.real (seen D (q n) (r n/2) x) ≤ b n := by
  let A k := E ∩ ⋂ n ≥ k, {x | μ.real (seen E (p n) (r n) x) *
    μ.real (seen E (q n) (r n) x) ≤ b n}
  have hm (k : ℕ) : MeasurableSet (A k) := by
    refine hE.inter (.iInter fun n => .iInter fun _ => measurableSet_le ?_ measurable_const)
    exact ((measurable_measure_prodMk_left (ν := μ) (seen_joint E (p n) (r n))).ennreal_toReal).mul
      (measurable_measure_prodMk_left (ν := μ) (seen_joint E (q n) (r n))).ennreal_toReal
  have hle : ν S ≤ ν (⋃ k, S ∩ π ⁻¹' A k) := by
    apply measure_mono_ae
    filter_upwards [hp.quasiMeasurePreserving.ae h] with x hx hxs
    have hxe := hse hxs
    obtain ⟨k,hk⟩ := eventually_atTop.mp (hx hxe)
    exact mem_iUnion.mpr ⟨k,hxs,hxe,mem_iInter₂.mpr hk⟩
  obtain ⟨k,hk⟩ := exists_measure_pos_of_not_measure_iUnion_null (hs.trans_le hle).ne'
  refine ⟨A k, inter_subset_left, hm k, hk, ?_⟩
  filter_upwards [eventually_ge_atTop k] with n hn x
  refine near_seen x ?_ (hb _)
  intro z hz
  have hsub (p : Block X) : seen (A k) p (r n) z ⊆ seen E p (r n) z := by
    rintro _ ⟨v,hv,hv'⟩
    exact ⟨v,hv.1,hv'⟩
  exact (mul_le_mul (measureReal_mono (hsub _)) (measureReal_mono (hsub _))
    measureReal_nonneg measureReal_nonneg).trans (mem_iInter₂.mp hz.2 n hn)

def envelope (π : Y → X) (E : Set X) (p q : Block X) (r : ℝ) : Set (X × (Y × Y) × V(m)) :=
  {z | π z.2.1.1 ∈ seen E p r z.1 ∧ π z.2.1.2 ∈ seen E q r z.1}

omit [CompactSpace X] [CompactSpace Y] [BorelSpace Y] [MetricSpace Y] in
theorem envelope_meas (hπ : Measurable π) :
    MeasurableSet (envelope (m := m) π E p q b) := by
  have h₁ : Measurable fun t : X × (Y × Y) × V(m) => (t.1, π t.2.1.1) :=
    measurable_fst.prodMk (hπ.comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))
  have h₂ : Measurable fun t : X × (Y × Y) × V(m) => (t.1, π t.2.1.2) :=
    measurable_fst.prodMk (hπ.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  exact (h₁ (seen_joint E p b)).inter (h₂ (seen_joint E q b))

omit [CompactSpace X] [CompactSpace Y] [BorelSpace Y] [MetricSpace Y] in
theorem envelope_mass (hp : MeasurePreserving π ν μ)
    (ρ : Measure V(m)) [IsProbabilityMeasure ρ]
    (h : ∀ x, μ.real (seen E p a x) * μ.real (seen E q a x) ≤ b) (hb : 0 ≤ b) :
    (μ.prod ((ν.prod ν).prod ρ)).real (envelope π E p q a) ≤ b := by
  rw [measureReal_def, Measure.prod_apply (envelope_meas hp.measurable)]
  have hbound : ∀ x, ((ν.prod ν).prod ρ) (Prod.mk x ⁻¹' envelope π E p q a) ≤
      ENNReal.ofReal b := by
    intro x
    have he : Prod.mk x ⁻¹' envelope (m := m) π E p q a =
        ((π ⁻¹' seen E p a x) ×ˢ (π ⁻¹' seen E q a x)) ×ˢ univ := by
      ext t
      simp [envelope]
    have hm (w : Block X) : MeasurableSet (seen E w a x) := measurable_prodMk_left (seen_joint E w a)
    rw [he, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
      hp.measure_preimage (hm _).nullMeasurableSet,hp.measure_preimage (hm _).nullMeasurableSet]
    have h' := ENNReal.ofReal_le_ofReal (h x)
    rwa [measureReal_def, measureReal_def, ← ENNReal.toReal_mul,
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))] at h'
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((lintegral_mono hbound).trans_eq (by simp))).trans_eq (ENNReal.toReal_ofReal hb)

end InvariantGraphs.TwoSided.Counting
