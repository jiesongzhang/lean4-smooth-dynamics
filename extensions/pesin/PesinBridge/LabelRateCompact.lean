import PesinBridge.LabelRateTest

/-!
# Compact sets for a finite likelihood test

Approximate the graph of a measurable predictor from within by a
compact set. Its projection gives a compact set of continuity inside
a prescribed conull set. The score may be replaced by a fixed penalty
off this compact set while retaining a strict lower bound on its mean.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace InvariantGraphs

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {Z : Set X}

/-- Lusin approximation with an arbitrary conull constraint on the
compact set. The constraint itself need not be measurable. -/
theorem exists_compact_continuousOn_of_ae_mem
    {Y : Type*} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {Q : X → Y}
    (hQ : Measurable Q) (hZ : ∀ᵐ x ∂μ, x ∈ Z) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ Z ∧ ContinuousOn Q K ∧ μ Kᶜ < δ := by
  obtain ⟨B, hB, hmB, hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hZ)
  let G := fun x => (x, Q x)
  let T := {p : X × Y | p.1 ∈ Bᶜ ∧ p.2 = Q p.1}
  have hG : Measurable G := measurable_id.prodMk hQ
  have hmT : MeasurableSet T :=
    (measurable_fst hmB.compl).inter (measurableSet_eq_fun measurable_snd (hQ.comp measurable_fst))
  obtain ⟨A, hA, hcA, hsmall⟩ :=
    hmT.exists_isCompact_sdiff_lt (measure_ne_top (μ.map G) _) hδ.ne'
  let K := Prod.fst '' A
  have hK (x : X) : x ∈ K ↔ G x ∈ A := by
    constructor
    · rintro ⟨⟨y, z⟩, hyz, rfl⟩
      have hz : z = Q y := (hA hyz).2
      exact hz ▸ hyz
    · exact fun hx => ⟨G x, hx, rfl⟩
  refine ⟨K, hcA.image continuous_fst, fun x hx => ?_, ?_, ?_⟩
  · by_contra hn
    exact (hA ((hK x).mp hx)).1 (hB hn)
  · rw [continuousOn_iff_isClosed]
    intro S hS
    refine ⟨Prod.fst '' (A ∩ Prod.snd ⁻¹' S),
      ((hcA.inter_right (hS.preimage continuous_snd)).image continuous_fst).isClosed, ?_⟩
    ext x
    constructor
    · exact fun hx => ⟨⟨G x, ⟨(hK x).mp hx.2, hx.1⟩, rfl⟩, hx.2⟩
    · rintro ⟨⟨p, ⟨hp, hs⟩, rfl⟩, hx⟩
      exact ⟨show Q p.1 ∈ S from (hA hp).2 ▸ (show p.2 ∈ S from hs), hx⟩
  · rw [Measure.map_apply hG (hmT.diff hcA.measurableSet)] at hsmall
    have he : Kᶜ =ᵐ[μ] G ⁻¹' (T \ A) := by
      filter_upwards [ae_iff.mpr (show μ {x | ¬x ∈ Bᶜ} = 0 by simpa using hzero)] with x hx
      exact not_congr (hK x) |>.trans (and_iff_right (show G x ∈ T from ⟨hx, rfl⟩)).symm
    rwa [measure_congr he]

variable {V : Type*} [TopologicalSpace V] [PolishSpace V] [MeasurableSpace V] [BorelSpace V]
    {n : ℕ} {Q : X → Fin n → ℝ} {G : X → V} {R : X → ℝ} {D : ℝ}

/-- The mean remains above the target after allowing for the cost of a
fallback probability and an additive error in each symbol probability. -/
theorem exists_compact_loss_test (hQ : Measurable Q) (hR : Measurable R)
    (hint : Integrable R μ) (hD : D < ∫ x, R x ∂μ) (hZ : ∀ᵐ x ∂μ, x ∈ Z)
    (hG : Measurable G) :
    ∃ θ ε : ℝ, 0 < θ ∧ 0 < ε ∧ ∃ K : Set X, IsCompact K ∧ K ⊆ Z ∧ ContinuousOn Q K ∧
      ContinuousOn G K ∧ ∃ W : X → ℝ, Measurable W ∧ Integrable W μ ∧
        (∀ x ∈ K, W x = R x) ∧ (∀ x ∉ K, Real.exp (W x) ≤ θ) ∧
        D < (∫ x, W x ∂μ) - Real.log (1 + θ + (Fintype.card (Fin n) : ℝ) * ε) := by
  let N := (Fintype.card (Fin n) : ℝ)
  have hN : 0 < 1 + N := by unfold N; positivity
  have ht := Real.one_lt_exp_iff.mpr (sub_pos.mpr hD)
  obtain ⟨θ, hθ, hθ'⟩ := exists_between (div_pos (sub_pos.mpr ht) hN)
  let c := Real.log (1 + θ + N * θ)
  have hc : c < (∫ x, R x ∂μ) - D := by
    unfold c N
    apply (Real.log_lt_iff_lt_exp (by positivity)).mpr
    have h := (lt_div_iff₀ hN).mp hθ'
    unfold N at h
    linarith only [h]
  let E := fun x => R x - Real.log θ
  have hE : Integrable E μ := hint.sub (integrable_const _)
  have hd := sub_pos.mpr hc
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt
    hE.hasFiniteIntegral.ne (ENNReal.ofReal_pos.mpr hd).ne'
  obtain ⟨K, hcK, hK, hcont, hμ⟩ :=
    exists_compact_continuousOn_of_ae_mem (hQ.prodMk hG) hZ hδ
  have hm := hcK.measurableSet.compl
  let W := fun x => R x - Kᶜ.indicator E x
  refine ⟨θ, θ, hθ, hθ, K, hcK, hK, hcont.fst, hcont.snd, W,
    hR.sub ((hR.sub measurable_const).indicator hm), hint.sub (hE.indicator hm), ?_, ?_, ?_⟩
  · intro x hx
    simp [W, hx]
  · intro x hx
    simp [W, E, hx, Real.exp_log hθ]
  · have he := (eNorm_integral_le_lintegral_eNorm E).trans_lt (hsmall Kᶜ hμ)
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff hd] at he
    change D < (∫ x, R x - Kᶜ.indicator E x ∂μ) - c
    rw [integral_sub hint (hE.indicator hm), integral_indicator hm]
    linarith only [(abs_lt.mp he).2]

end InvariantGraphs
