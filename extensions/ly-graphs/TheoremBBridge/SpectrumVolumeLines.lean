import TheoremBBridge.SpectrumVolumeLine
import TheoremBBridge.SpectrumVolumeCenter

/-!
# The three-dimensional base from continuous invariant lines

The center exponent can be positive on average while local contractions
are allowed. Pointwise comparisons of the length expansions yield strict
gaps for their integrals. A third slower line, when given, has its
exponent uniquely fixed by these data.
-/

open MeasureTheory Filter Manifold Bundle Set ErgodicTheory ErgodicTheory.Entropy
open RenormalisationCLT.Pesin SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology ContDiff MeasureTheory

namespace LedrappierYoung

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

namespace InvariantTangentLine

variable {d : ℕ} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [ChartedSpace E(d) M] [IsManifold I(d) ∞ M]
    [RiemannianBundle TX(d,M)] [IsContMDiffRiemannianBundle I(d) ∞ E(d) TX(d,M)]
    {α : ℝ} {μ : Measure M} [IsProbabilityMeasure μ]
    {L P : ∀ x : M, Submodule ℝ (TangentSpace I(d) x)}

/-- All vectors in the given line have the stated rate. -/
theorem ae_line_rate (f : C1PlusHolderDiffeo I(d) M α) (he : Ergodic f μ)
    (h : InvariantTangentLine d f L) :
    ∀ᵐ x ∂μ, ∀ v ∈ L x, v ≠ 0 → HasRate (tangentNorm d f x v) (lineExponent d μ f L) := by
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) TX(d,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) TX(d,M) := ⟨g, hg.continuous, hg'⟩
  exact h.ae_rate (T := f.toHomeomorph.toEquiv) he f.holder.1 f.holder_symm.1

theorem ae_exponentsAt (f : C1PlusHolderDiffeo I(d) M α) (he : Ergodic f μ)
    (h : InvariantTangentLine d f L) :
    ∀ᵐ x ∂μ, lineExponent d μ f L ∈ exponentsAt I(d) f x := by
  filter_upwards [h.ae_line_rate f he] with x hx
  obtain ⟨v, hv, hn⟩ := h.nontrivial x
  exact ⟨v, hn, (hx v hv hn).2⟩

theorem log_integrable (f : C1PlusHolderDiffeo I(d) M α) (h : InvariantTangentLine d f L) :
    Integrable (fun x => Real.log (lineExpansion d f L x)) μ := by
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) TX(d,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) TX(d,M) := ⟨g, hg.continuous, hg'⟩
  have hp := h.expansion_pos (T := f.toHomeomorph.toEquiv) f.holder.1 f.holder_symm.1
  have ht := (h.continuous_expansion f.holder.1).log (fun x => (hp x).ne')
  exact ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A one-step comparison after raising one expansion to a natural power
includes ordinary domination and the squared center comparison. -/
theorem exponent_lt_of_pow (f : C1PlusHolderDiffeo I(d) M α)
    (h : InvariantTangentLine d f L) (hP : InvariantTangentLine d f P) (n : ℕ)
    (hlt : ∀ᵐ x ∂μ, lineExpansion d f L x ^ n < lineExpansion d f P x) :
    (n : ℝ) * lineExponent d μ f L < lineExponent d μ f P := by
  have hp := h.expansion_pos (T := f.toHomeomorph.toEquiv) f.holder.1 f.holder_symm.1
  let u := fun x => (n : ℝ) * Real.log (lineExpansion d f L x)
  let v := fun x => Real.log (lineExpansion d f P x)
  have hu : Integrable u μ := (h.log_integrable f).const_mul _
  have hv : Integrable v μ := hP.log_integrable f
  have hlt' : ∀ᵐ x ∂μ, u x < v x := by
    filter_upwards [hlt] with x hx
    exact (Real.log_pow _ n).symm.trans_lt (Real.log_lt_log (pow_pos (hp x) _) hx)
  have hle : u ≤ᵐ[μ] v := hlt'.mono fun _ hx => hx.le
  unfold lineExponent
  rw [← integral_const_mul]
  refine (integral_mono_ae hu hv hle).lt_of_ne fun he => ?_
  obtain ⟨x, hx, hx'⟩ := (hlt'.and ((integral_eq_iff_of_ae_le hu hv hle).mp he)).exists
  exact hx.ne hx'

theorem exponent_pos (f : C1PlusHolderDiffeo I(d) M α)
    (h : InvariantTangentLine d f L) (hex : ∀ᵐ x ∂μ, 1 < lineExpansion d f L x) :
    0 < lineExponent d μ f L := by
  simpa only [Nat.cast_zero, zero_mul] using
    h.exponent_lt_of_pow f h 0 (μ := μ) (by simpa only [pow_zero] using hex)

end InvariantTangentLine

variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    {α a c s : ℝ} {μ : Measure M} [IsProbabilityMeasure μ]
    {U C S : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

/-- Even the slow exponent of a frame chosen separately for each orbit
is determined on a common regular set. -/
theorem RatesRealized.ae_center_slow (f : C1PlusHolderDiffeo I(3) M α) (he : Ergodic f μ)
    (h : RatesRealized 3 μ f (centerBaseRates a c)) (hc : 0 < c) (ha : c < a) :
    ∀ᵐ x ∂μ, ∀ s < c, s ∈ exponentsAt I(3) f x → s = -(a+c) := by
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(3) TX(3,M) := ⟨g, hg.continuous, hg'⟩
  have hdec : StrictAnti (centerBaseRates a c) := by
    rw [Fin.strictAnti_iff_succ_lt]
    intro i
    fin_cases i
    · exact ha
    · change -(a+c) < c
      linarith
  obtain ⟨V, W, H⟩ := h.simple_spectrum (T := f.toHomeomorph.toMeasurableEquiv)
    hdec he f.holder.1 f.holder_symm.1
  filter_upwards [H.full] with x hx s hs hx'
  obtain ⟨i, rfl⟩ := (H.exponentsAt_eq hx).subset hx'
  fin_cases i
  · exact ((hs.trans ha).ne rfl).elim
  · exact (hs.ne rfl).elim
  · rfl

/-- Identify any constant rate below the center. -/
theorem RatesRealized.center_slow (f : C1PlusHolderDiffeo I(3) M α) (he : Ergodic f μ)
    (h : RatesRealized 3 μ f (centerBaseRates a c)) (hc : 0 < c) (ha : c < a)
    (hs : s < c) (hr : ∀ᵐ x ∂μ, s ∈ exponentsAt I(3) f x) : s = -(a+c) := by
  obtain ⟨x, hx, hx'⟩ := ((h.ae_center_slow f he hc ha).and hr).exists
  exact hx s hs hx'

variable [ConnectedSpace M] [IsRiemannianManifold I(3) M]

/-- Two continuous invariant lines with positive, ordered average expansions
determine the base spectrum and entropy. -/
theorem center_base_of_lines (f : C1PlusHolderDiffeo I(3) M α) (he : Ergodic f μ)
    (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hU : InvariantTangentLine 3 f U) (hC : InvariantTangentLine 3 f C)
    (hc : 0 < lineExponent 3 μ f C) (ha : lineExponent 3 μ f C < lineExponent 3 μ f U) :
    RatesRealized 3 μ f (centerBaseRates (lineExponent 3 μ f U) (lineExponent 3 μ f C)) ∧
      ksEntropy μ f = ((lineExponent 3 μ f U + lineExponent 3 μ f C : ℝ) : EReal) :=
  center_base_of_volume f he hv hc ha (hU.ae_exponentsAt f he) (hC.ae_exponentsAt f he)

/-- The third line has a determined rate, in particular strictly below
the negative of the fast exponent. -/
theorem center_slow_of_lines (f : C1PlusHolderDiffeo I(3) M α) (he : Ergodic f μ)
    (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hU : InvariantTangentLine 3 f U) (hC : InvariantTangentLine 3 f C)
    (hS : InvariantTangentLine 3 f S) (hc : 0 < lineExponent 3 μ f C)
    (ha : lineExponent 3 μ f C < lineExponent 3 μ f U)
    (hs : lineExponent 3 μ f S < lineExponent 3 μ f C) :
    lineExponent 3 μ f S = -(lineExponent 3 μ f U + lineExponent 3 μ f C) :=
  (center_base_of_lines f he hv hU hC hc ha).1.center_slow f he hc ha hs (hS.ae_exponentsAt f he)

end LedrappierYoung
