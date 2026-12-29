import SmoothDynamicsErgodic.BundleSpectrum

/-!
# Smooth factors with an almost surely surjective derivative

The comparison of the two-sided growth flags needs surjectivity only at
the point where they are compared. The largest vertical exponent need
not exist. In particular the comparison includes local diffeomorphisms.
-/

noncomputable section

open MeasureTheory ErgodicTheory Manifold Bundle Filter Module
open SmoothDynamics.GrowthTransport SmoothDynamics.ExactFlags SmoothDynamics.MatrixFlags
open SmoothDynamics.QuotientFlags SmoothDynamics.Frame
open scoped Topology

namespace LedrappierYoung

variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {F : X ≃ᵐ X} {n d : ℕ}

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

private theorem matrix_quotient (hF : Ergodic F ν)
    (A : X → Matrix (Fin n) (Fin n) ℝ) (B : X → Matrix (Fin d) (Fin d) ℝ)
    (p : X → E(n) →L[ℝ] E(d))
    (ha : ∀ z, (A z).det ≠ 0) (hma : Measurable A)
    (hia : IntegrableLogNorm A ν) (hia' : IntegrableLogNorm (fun z => (A z)⁻¹) ν)
    (hb : ∀ z, (B z).det ≠ 0) (hmb : Measurable B)
    (hib : IntegrableLogNorm B ν) (hib' : IntegrableLogNorm (fun z => (B z)⁻¹) ν)
    (hp : ∀ᵐ z ∂ν, Function.Surjective (p z))
    (hcomm : ∀ z v, p (F z) (Matrix.toEuclideanCLM (𝕜 := ℝ) (A z) v) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (B z) (p z v))
    (hbound : ∃ C : ℝ, 0 < C ∧ ∀ z, ‖p z‖ ≤ C) :
    ∀ᵐ z ∂ν, ∃ U V, ExactAt F A B p z U V := by
  filter_upwards [ae_flags hF A ha hma hia hia', ae_flags hF B hb hmb hib hib',
    isUltrametricGrowth_lambdaBar hF ha hma hia hia',
    isUltrametricGrowth_lambdaBar hF hb hmb hib hib', hp] with z hz hy hgA hgB hs
  obtain ⟨U, htU, hiU, hpU, hrU, hsU⟩ := hz
  obtain ⟨V, htV, hiV, hpV, hrV, hsV⟩ := hy
  have hu : Regular F A z U := ⟨hgA, htU, hiU, hpU, hrU, hsU⟩
  have hv : Regular F B z V := ⟨hgB, htV, hiV, hpV, hrV, hsV⟩
  have hmap : ∀ i, (U i).map (p z).toLinearMap = V i := by
    refine map_eq_of_growth (p := (p z).toLinearMap) hs htU hiV hpU hrV
      (fun v _ => ⟨forward_bound hcomm hbound z v, ?_⟩)
    rw [backward_eq, backward_eq]
    exact forward_bound (backward_comm ha hb hcomm) hbound z v
  refine ⟨U, V, hu, hv, hmap, hu.vertical hiV hmap, multiplicity hmap, fun t => ?_⟩
  rw [hu.slow_eq, hv.slow_eq, map_band hmap]

section Manifold

variable {N M : Type} [MetricSpace N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [ChartedSpace E(n) N] [IsManifold I(n) 1 N] [RiemannianBundle TX(n,N)]
  [IsContinuousRiemannianBundle E(n) TX(n,N)]
  [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [ChartedSpace E(d) M] [IsManifold I(d) 1 M] [RiemannianBundle TX(d,M)]
  [IsContinuousRiemannianBundle E(d) TX(d,M)]
  {T : N ≃ᵐ N} {f : M ≃ᵐ M} {proj : N → M} {ρ : Measure N} [IsProbabilityMeasure ρ]

/-- The multiplicity tables for a smooth factor. The vertical spectrum
can be empty, and the exceptional set is independent of the rate. -/
theorem ae_factor_spectrum (he : Ergodic T ρ)
    (hT : ContMDiff I(n) I(n) 1 T) (hTi : ContMDiff I(n) I(n) 1 T.symm)
    (hf : ContMDiff I(d) I(d) 1 f) (hfi : ContMDiff I(d) I(d) 1 f.symm)
    (hproj : ContMDiff I(n) I(d) 1 proj)
    (hs : ∀ᵐ z ∂ρ, Function.Surjective (mfderiv I(n) I(d) proj z))
    (hfac : Function.Semiconj proj T f) :
    ∃ mT mf, ∀ᵐ z ∂ρ, SpectrumAt n d T.toEquiv f.toEquiv proj mT mf z := by
  let u := SmoothDynamics.Frame.choose n N
  let l := SmoothDynamics.Frame.choose d M
  let A := gen u T ∘ id
  let B := gen l f ∘ (proj ∘ id)
  let p := mat u l proj ∘ id
  have hid : Function.Semiconj id T T.toEquiv := fun _ => rfl
  obtain ⟨ha, hma, hia, hia'⟩ := gen_spec u T.toEquiv hT hTi measurable_id ρ
  obtain ⟨hb, hmb, hib, hib'⟩ :=
    gen_spec l f.toEquiv hf hfi (hproj.continuous.measurable.comp measurable_id) ρ
  obtain ⟨_, C, hc, hC⟩ := mat_spec u l hproj
  have hq := matrix_quotient he A B p ha hma hia hia' hb hmb hib hib'
    (hs.mono fun z hz => mat_surjective u l z hz)
    (mat_semiconj u l hT hf hproj hfac hid) ⟨C, hc, hC⟩
  obtain ⟨mT, hu⟩ := ae_ranks he A ha hma hia hia'
  obtain ⟨mf, hl⟩ := ae_ranks he B hb hmb hib hib'
  refine ⟨mT, mf, ?_⟩
  filter_upwards [hq, hu, hl] with z hz hzU hzV
  obtain ⟨U, V, H⟩ := hz
  exact intrinsic_of_exact (u := u) (l := l) (F := T.toEquiv) (f := f.toEquiv)
    hT hTi hf hfi hfac hid H (hzU U H.up) (hzV V H.base)

end Manifold

end LedrappierYoung
