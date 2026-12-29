import TheoremBBridge.Spectrum

/-!
# The three base and two vertical rates of a center graph

The extra inverse rate may be read from a single typical point. It
does not need to be prescribed as a constant along the graph.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology

namespace LedrappierYoung

section Lists

variable {a c b : ℝ}

/-- The volume-preserving base spectrum in decreasing order. -/
noncomputable def centerBaseRates (a c : ℝ) : Fin 3 → ℝ := ![a, c, -(a+c)]

/-- The ordered list after adjoining the two vertical rates. -/
noncomputable def centerGraphRates (a c b : ℝ) : Fin 5 → ℝ := ![a, a-c, c, -(a+c), -b]

theorem centerBaseRates_strict (hc : 0 < c) (ha : 2*c < a) :
    StrictAnti (centerBaseRates a c) := by
  rw [Fin.strictAnti_iff_succ_lt]
  intro i
  fin_cases i
  · change c < a
    linarith
  · change -(a+c) < c
    linarith

theorem centerBaseRates_ne (hc : 0 < c) (ha : 2*c < a) :
    ∀ i, centerBaseRates a c i ≠ 0 := by
  intro i
  fin_cases i
  · exact (show 0 < a by linarith).ne'
  · exact hc.ne'
  · exact (show -(a+c) < 0 by linarith).ne

theorem centerBaseRates_pos (hc : 0 < c) (ha : 2*c < a) :
    ∀ i, 0 < centerBaseRates a c i ↔ i.val < 2 := by
  intro i
  fin_cases i
  · exact iff_of_true (show 0 < a by linarith) (by decide)
  · exact iff_of_true hc (by decide)
  · exact iff_of_false (show ¬0 < -(a+c) by linarith) (by decide)

theorem centerBaseRates_inverse_pos (hc : 0 < c) (ha : 2*c < a) :
    ∀ i : Fin 3, 0 < -centerBaseRates a c i.rev ↔ i.val < 1 := by
  intro i
  fin_cases i
  · exact iff_of_true (show 0 < -(-(a+c)) by linarith) (by decide)
  · exact iff_of_false (show ¬0 < -c by linarith) (by decide)
  · exact iff_of_false (show ¬0 < -a by linarith) (by decide)

theorem centerGraphRates_strict (hc : 0 < c) (ha : 2*c < a) (hb : a+c < b) :
    StrictAnti (centerGraphRates a c b) := by
  rw [Fin.strictAnti_iff_succ_lt]
  intro i
  fin_cases i
  · change a-c < a
    linarith
  · change c < a-c
    linarith
  · change -(a+c) < c
    linarith
  · exact neg_lt_neg hb

theorem centerGraphRates_ne (hc : 0 < c) (ha : 2*c < a) (hb : a+c < b) :
    ∀ i, centerGraphRates a c b i ≠ 0 := by
  intro i
  fin_cases i
  · exact (show 0 < a by linarith).ne'
  · exact (show 0 < a-c by linarith).ne'
  · exact hc.ne'
  · exact (show -(a+c) < 0 by linarith).ne
  · exact (show -b < 0 by linarith).ne

theorem centerGraphRates_pos (hc : 0 < c) (ha : 2*c < a) (hb : a+c < b) :
    ∀ i, 0 < centerGraphRates a c b i ↔ i.val < 3 := by
  intro i
  fin_cases i
  · exact iff_of_true (show 0 < a by linarith) (by decide)
  · exact iff_of_true (show 0 < a-c by linarith) (by decide)
  · exact iff_of_true hc (by decide)
  · exact iff_of_false (show ¬0 < -(a+c) by linarith) (by decide)
  · exact iff_of_false (show ¬0 < -b by linarith) (by decide)

theorem centerGraphRates_inverse_pos (hc : 0 < c) (ha : 2*c < a) (hb : a+c < b) :
    ∀ i : Fin 5, 0 < -centerGraphRates a c b i.rev ↔ i.val < 2 := by
  intro i
  fin_cases i
  · exact iff_of_true (show 0 < -(-b) by linarith) (by decide)
  · exact iff_of_true (show 0 < -(-(a+c)) by linarith) (by decide)
  · exact iff_of_false (show ¬0 < -c by linarith) (by decide)
  · exact iff_of_false (show ¬0 < -(a-c) by linarith) (by decide)
  · exact iff_of_false (show ¬0 < -a by linarith) (by decide)

theorem inverse_rates_strict {k : ℕ} {r : Fin k → ℝ} (hr : StrictAnti r) :
    StrictAnti (fun i : Fin k => -r i.rev) :=
  fun _ _ hij => neg_lt_neg (hr (Fin.rev_lt_rev.mpr hij))

end Lists

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

section OneSpace

variable {d k : ℕ} {M : Type} [MetricSpace M] [MeasurableSpace M]
    [ChartedSpace E(d) M] [RiemannianBundle TX(d,M)]
    {f : M ≃ᵐ M} {μ : Measure M} [IsProbabilityMeasure μ] {U : Set M} {r : Fin d → ℝ}
    {lam : Fin k → ℝ} {W : ∀ x : M, Fin k → Submodule ℝ (TangentSpace I(d) x)}

/-- Passing from one regular fiber to all typical points uses the constant
spectrum, without making a measurable selection of vectors. -/
theorem TangentSpectrum.realized_iff (S : TangentSpectrum μ f U lam W) :
    RatesRealized d μ f r ↔ range r ⊆ range lam := by
  constructor
  · rintro h _ ⟨i, rfl⟩
    obtain ⟨x, hx, v, hv, hr⟩ := (S.full.and (h i)).exists
    obtain ⟨j, hj⟩ := (S.rates x hx).forward v hv
    exact ⟨j, tendsto_nhds_unique hj.2 hr.2⟩
  · intro h i
    obtain ⟨j, hj⟩ := h (mem_range_self i)
    filter_upwards [S.full] with x hx
    obtain ⟨v, hv, hr, _⟩ := (S.rates x hx).realized j
    exact ⟨v, hv, hj ▸ hr⟩

end OneSpace

section Center

variable {N M : Type} [MetricSpace N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
    [ChartedSpace E(5) N] [IsManifold I(5) 1 N] [RiemannianBundle TX(5,N)]
    [IsContinuousRiemannianBundle E(5) TX(5,N)]
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [ChartedSpace E(3) M] [IsManifold I(3) 1 M] [RiemannianBundle TX(3,M)]
    [IsContinuousRiemannianBundle E(3) TX(3,M)]
    {F : N ≃ᵐ N} {f : M ≃ᵐ M} {proj : N → M} {φ : M → N}
    {ν : Measure N} [IsProbabilityMeasure ν] {μ : Measure M} [IsProbabilityMeasure μ]
    {a c : ℝ}

/-- Adjoin the vertical rates to the three base rates. Only the slow
vertical bound is used to place the fastest inverse rate. The two
vertical witnesses may vary pointwise. -/
theorem RatesRealized.centerLift (h : RatesRealized 3 μ f (centerBaseRates a c))
    (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(5) I(5) 1 F) (hFi : ContMDiff I(5) I(5) 1 F.symm)
    (hf : ContMDiff I(3) I(3) 1 f) (hfi : ContMDiff I(3) I(3) 1 f.symm)
    (hproj : IsSubmersion I(5) I(3) 1 proj) (hfac : Function.Semiconj proj F f)
    (hφ : MeasurePreserving φ μ ν)
    (hvert : ∀ᵐ x ∂μ, ∃ s : ℝ, s < -a ∧ verticalRates 5 3 F.toEquiv proj (φ x) = {s-c, a-c}) :
    ∃ b : ℝ, a+c < b ∧ RatesRealized 5 ν F (centerGraphRates a c b) := by
  have he' := hp.ergodic_of_ergodic_semiconj he f.measurable hfac
  obtain ⟨_, lam, _, _, _, R⟩ := derivative_splitting (SmoothDynamics.Frame.choose 5 N) he hF hFi
  obtain ⟨_, r, _, _, _, Q⟩ := derivative_splitting (SmoothDynamics.Frame.choose 3 M) he' hf hfi
  have S := R.tangent_spectrum hF hFi
  have H := Q.tangent_spectrum hf hfi
  have hbase : range (centerBaseRates a c) ⊆ range r := H.realized_iff.mp h
  have hgraph := S.spectrum_union H he hp hF hFi hf hfi hproj hfac
  obtain ⟨x, hx, s, hs, hv⟩ := ((hφ.quasiMeasurePreserving.ae hgraph).and hvert).exists
  refine ⟨c-s, by linarith, S.realized_iff.mpr ?_⟩
  rw [hx, hv]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact .inl (hbase (mem_range_self 0))
  · exact .inr (mem_insert_of_mem _ (mem_singleton _))
  · exact .inl (hbase (mem_range_self 1))
  · exact .inl (hbase (mem_range_self 2))
  · change -(c-s) ∈ _
    rw [neg_sub]
    exact .inr (mem_insert _ _)

end Center
end LedrappierYoung
