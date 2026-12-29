import TheoremBBridge.SpectrumCore
import TheoremBBridge.SpectrumRank
import TheoremBBridge.SpectrumMetric

/-!
# The spectra of a smooth factor, in the indexing of the entropy flags

Compare the canonical real-indexed Oseledets spaces and the finite tangent
flags by the two-sided derivative test. This identifies the level of each
base exponent upstairs, including when it is also a vertical rate.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology

namespace LedrappierYoung

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

section OneSpace

variable {d k : ℕ} {M : Type} [MetricSpace M] [MeasurableSpace M]
    [ChartedSpace E(d) M] [RiemannianBundle TX(d,M)]
    {f : M ≃ᵐ M} {x : M} {b : Fin k → ℝ} {V : Fin k → Submodule ℝ (TangentSpace I(d) x)}
    {P : ℝ → Submodule ℝ (TangentSpace I(d) x)}

/-- Equality of the finite-list and real-indexed spaces at a shared rate. -/
theorem TangentRates.space_eq (H : TangentRates d f x b V)
    (h : TangentSplitting d f.toEquiv x P) (j : Fin k) : V j = P (b j) := by
  ext v
  exact (H.test j v).trans (h.test _ v).symm

/-- A rate occurs in the list if and only if its pure space is nontrivial. -/
theorem TangentRates.in_range (H : TangentRates d f x b V)
    (h : TangentSplitting d f.toEquiv x P) (r : ℝ) : r ∈ range b ↔ P r ≠ ⊥ := by
  constructor
  · rintro ⟨j, rfl⟩
    rw [← H.space_eq h j]
    exact H.space_nonzero j
  · intro hr
    obtain ⟨v, hv, hn⟩ := (Submodule.ne_bot_iff _).mp hr
    have hi := ((h.test r v).mp hv).resolve_left hn
    obtain ⟨j, hj⟩ := H.forward v hn
    exact ⟨j, tendsto_nhds_unique hj.2 hi.1.2⟩

variable {μ : Measure M} [IsProbabilityMeasure μ] {A : Set M}
    {W : ∀ y : M, Fin k → Submodule ℝ (TangentSpace I(d) y)}

/-- The pointwise nonzero-rate condition is exactly the corresponding
test on any tangent spectrum. -/
theorem TangentSpectrum.noZeroRate_iff (H : TangentSpectrum μ f A b W) :
    NoZeroRate d μ f ↔ ∀ j, b j ≠ 0 := by
  constructor
  · intro hn j hj
    obtain ⟨y, hy, hy'⟩ := (H.full.and hn).exists
    obtain ⟨v, hv, hr, _⟩ := (H.rates y hy).realized j
    exact hy' v hv (hj ▸ hr)
  · intro hn
    filter_upwards [H.full] with y hy v hv hr
    obtain ⟨j, hj⟩ := (H.rates y hy).forward v hv
    exact hn j (tendsto_nhds_unique hj.2 hr.2)

end OneSpace

section TwoSpaces

variable {n d k l : ℕ} {N M : Type}
    [MetricSpace N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
    [ChartedSpace E(n) N] [IsManifold I(n) 1 N] [RiemannianBundle TX(n,N)]
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [ChartedSpace E(d) M] [IsManifold I(d) 1 M] [RiemannianBundle TX(d,M)]
    {F : N ≃ᵐ N} {f : M ≃ᵐ M} {proj : N → M}
    {ν : Measure N} [IsProbabilityMeasure ν] {μ : Measure M}
    {U : Set N} {A : Set M} {a : Fin k → ℝ} {b : Fin l → ℝ}
    {W : ∀ z : N, Fin k → Submodule ℝ (TangentSpace I(n) z)}
    {V : ∀ x : M, Fin l → Submodule ℝ (TangentSpace I(d) x)}

omit [BorelSpace N] [CompactSpace N] [IsManifold I(n) 1 N]
  [BorelSpace M] [CompactSpace M] [IsManifold I(d) 1 M] in
/-- The actual projection, the rank of its kernel on each exponent space,
and all vertical-only rates are read from the same pair of tangent flags. -/
theorem TangentSpectrum.factor_of_spectrumAt
    (S : TangentSpectrum ν F U a W) (H : TangentSpectrum μ f A b V)
    (hp : MeasurePreserving proj ν μ)
    {mF mf : ℝ → ℕ} (h : ∀ᵐ z ∂ν, SpectrumAt n d F.toEquiv f.toEquiv proj mF mf z) :
    (∀ j, ∃ i, a i = b j) ∧
      ∀ᵐ z ∂ν,
       (∀ i j, a i = b j →
          (W z i).map (mfderiv I(n) I(d) proj z).toLinearMap = V (proj z) j ∧
          finrank ℝ (W z i) = finrank ℝ (V (proj z) j) +
            finrank ℝ (W z i ⊓ LinearMap.ker (mfderiv I(n) I(d) proj z).toLinearMap :
              Submodule ℝ (TangentSpace I(n) z))) ∧
       (∀ i, a i ∉ range b → W z i ≤ LinearMap.ker (mfderiv I(n) I(d) proj z).toLinearMap) := by
  have hall := (S.full.and (hp.quasiMeasurePreserving.ae H.full)).and h
  constructor
  · obtain ⟨z, ⟨hz, hx⟩, P, Q, hP, hQ, _, hmap, _⟩ := hall.exists
    intro j
    apply ((S.rates z hz).in_range hP (b j)).mpr
    intro he
    have hne := ((H.rates (proj z) hx).in_range hQ (b j)).mp (mem_range_self j)
    rw [← hmap, he, Submodule.map_bot] at hne
    exact hne rfl
  · filter_upwards [hall] with z hz
    obtain ⟨⟨hu, hx⟩, P, Q, hP, hQ, hrank, hmap, hdim, _⟩ := hz
    have hw := S.rates z hu
    have hv := H.rates (proj z) hx
    constructor
    · intro i j he
      rw [hw.space_eq hP i, hv.space_eq hQ j, he]
      refine ⟨hmap _, ?_⟩
      rw [(hrank _).1, (hrank _).2, hdim]
    · intro i hi
      have hb : Q (a i) = ⊥ := not_ne_iff.mp (mt (hv.in_range hQ _).mpr hi)
      rw [hw.space_eq hP i]
      intro v hv'
      have hm : mfderiv I(n) I(d) proj z v ∈ Q (a i) := by
        rw [← hmap]
        exact ⟨v, hv', rfl⟩
      rwa [hb, Submodule.mem_bot] at hm

variable [IsContinuousRiemannianBundle E(n) TX(n,N)] [IsContinuousRiemannianBundle E(d) TX(d,M)]

/-- The derivative maps each matching space onto its counterpart.
An almost surely full-rank C¹ projection suffices. -/
theorem TangentSpectrum.factor_surjective
    (S : TangentSpectrum ν F U a W) (H : TangentSpectrum μ f A b V)
    (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 f) (hfi : ContMDiff I(d) I(d) 1 f.symm)
    (hproj : ContMDiff I(n) I(d) 1 proj)
    (hs : ∀ᵐ z ∂ν, Function.Surjective (mfderiv I(n) I(d) proj z))
    (hfac : Function.Semiconj proj F f) :
    ∀ j, ∃ i, a i = b j ∧ ∀ᵐ z ∂ν,
      (W z i).map (mfderiv I(n) I(d) proj z).toLinearMap = V (proj z) j ∧
      finrank ℝ (W z i) = finrank ℝ (V (proj z) j) +
        finrank ℝ (W z i ⊓ LinearMap.ker (mfderiv I(n) I(d) proj z).toLinearMap :
          Submodule ℝ (TangentSpace I(n) z)) := by
  obtain ⟨_, _, h⟩ := ae_factor_spectrum he hF hFi hf hfi hproj hs hfac
  obtain ⟨hin, hmatch⟩ := S.factor_of_spectrumAt H hp h
  intro j
  obtain ⟨i, hi⟩ := hin j
  exact ⟨i, hi, hmatch.mono fun _ hz => hz.1 i j hi⟩

/-- The base list is a subsequence of the upper list. -/
theorem TangentSpectrum.factor_inclusion
    (S : TangentSpectrum ν F U a W) (H : TangentSpectrum μ f A b V)
    (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 f) (hfi : ContMDiff I(d) I(d) 1 f.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj) (hfac : Function.Semiconj proj F f) :
    ∀ j, ∃ i, a i = b j := by
  obtain ⟨_, _, h⟩ := ae_factor_spectrum he hF hFi hf hfi hproj.contMDiff
    (.of_forall (surjective_mfderiv hproj)) hfac
  exact (S.factor_of_spectrumAt H hp h).1

/-- The set of actual exponents is the union of the base and vertical
spectra. Repeated rates are counted by the rank formula above. -/
theorem TangentSpectrum.spectrum_union
    (S : TangentSpectrum ν F U a W) (H : TangentSpectrum μ f A b V)
    (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 f) (hfi : ContMDiff I(d) I(d) 1 f.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj) (hfac : Function.Semiconj proj F f) :
    ∀ᵐ z ∂ν, range a = range b ∪ verticalRates n d F.toEquiv proj z := by
  obtain ⟨_, _, h⟩ := ae_factor_spectrum he hF hFi hf hfi hproj.contMDiff
    (.of_forall (surjective_mfderiv hproj)) hfac
  obtain ⟨hin, hex⟩ := S.factor_of_spectrumAt H hp h
  filter_upwards [S.full, hex] with z hz hz'
  have R := S.rates z hz
  ext r
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : a i ∈ range b
    · exact .inl hi
    obtain ⟨v, hv, h₁, h₂⟩ := R.realized i
    have hw : v ∈ W z i := (R.test _ _).mpr (.inr ⟨h₁, h₂⟩)
    exact .inr ⟨v, hz'.2 i hi hw, hv, h₁⟩
  · rintro (⟨j, rfl⟩ | ⟨v, _, hv, hr⟩)
    · exact hin j
    obtain ⟨i, hi⟩ := R.forward v hv
    exact ⟨i, tendsto_nhds_unique hi.2 hr.2⟩

variable [IsProbabilityMeasure μ]

/-- Hyperbolicity descends through a smooth submersion. No regular
splitting or exponent list needs to be supplied by the caller. -/
theorem NoZeroRate.factor (hn : NoZeroRate n ν F)
    (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 f) (hfi : ContMDiff I(d) I(d) 1 f.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj) (hfac : Function.Semiconj proj F f) :
    NoZeroRate d μ f := by
  have he' := hp.ergodic_of_ergodic_semiconj he f.measurable hfac
  obtain ⟨_, _, _, _, _, R⟩ := derivative_splitting (SmoothDynamics.Frame.choose n N) he hF hFi
  obtain ⟨_, _, _, _, _, Q⟩ := derivative_splitting (SmoothDynamics.Frame.choose d M) he' hf hfi
  have S := R.tangent_spectrum hF hFi
  have H := Q.tangent_spectrum hf hfi
  refine H.noZeroRate_iff.mpr fun j hj => ?_
  obtain ⟨i, hi⟩ := S.factor_inclusion H he hp hF hFi hf hfi hproj hfac j
  exact S.noZeroRate_iff.mp hn i (hi.trans hj)

end TwoSpaces
end LedrappierYoung
