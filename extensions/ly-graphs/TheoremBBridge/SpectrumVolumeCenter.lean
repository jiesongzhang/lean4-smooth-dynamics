import TheoremBBridge.SpectrumVolumeEntropy
import TheoremBBridge.SpectrumCenter

/-!
# Completing the volume spectrum in dimension three

Start from just two distinct positive rates. Positivity of entropy
supplies a third, negative rate. The entropy sums in both time
directions give the missing value and the base entropy simultaneously.
-/

open MeasureTheory Filter Manifold Bundle Set ErgodicTheory ErgodicTheory.Entropy
open RenormalisationCLT.Pesin SmoothDynamics.Frame
open scoped Topology ContDiff MeasureTheory

namespace LedrappierYoung

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

section Simple

variable {d : ℕ} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [ChartedSpace E(d) M] [IsManifold I(d) ∞ M]
    [RiemannianBundle TX(d,M)] [IsContMDiffRiemannianBundle I(d) ∞ E(d) TX(d,M)]
    {α : ℝ} {μ : Measure M} [IsProbabilityMeasure μ] {r : Fin d → ℝ}

/-- Realization in either of the two spectral conventions. -/
theorem ratesRealized_iff_exponentsAt (f : C1PlusHolderDiffeo I(d) M α) (he : Ergodic f μ) :
    RatesRealized d μ f r ↔ ∀ i, ∀ᵐ x ∂μ, r i ∈ exponentsAt I(d) f x := by
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) TX(d,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) TX(d,M) := ⟨g, hg.continuous, hg'⟩
  obtain ⟨_, _, _, _, _, R⟩ := derivative_splitting (SmoothDynamics.Frame.choose d M)
    (T := f.toHomeomorph.toMeasurableEquiv) he f.holder.1 f.holder_symm.1
  have S := R.tangent_spectrum f.holder.1 f.holder_symm.1
  constructor
  · intro h i
    filter_upwards [h i] with x hx
    obtain ⟨v, hv, hr⟩ := hx
    exact ⟨v, hv, hr.2⟩
  · intro h
    refine S.realized_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨x, hx, hi⟩ := (S.full.and (h i)).exists
    exact (S.exponentsAt_eq hx).subset hi

private theorem sum_of_balance
    (h : (∑ i with 0 < r i, r i) = ∑ i : Fin d with 0 < -r i.rev, -r i.rev) :
    ∑ i, r i = 0 := by
  rw [Finset.sum_filter, Finset.sum_filter] at h
  have hi := Equiv.sum_comp Fin.revPerm (fun i : Fin d => if 0 < -r i then -r i else 0)
  calc
    ∑ i, r i = (∑ i, if 0 < r i then r i else 0) -
        ∑ i, if 0 < -r i then -r i else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> linarith
    _ = 0 := sub_eq_zero.mpr (h.trans hi)

variable [ConnectedSpace M] [IsRiemannianManifold I(d) M]

/-- For a simple nonzero spectrum the two entropy identities
give a vanishing sum of exponents without a determinant hypothesis. -/
theorem RatesRealized.sum_zero_of_volume (f : C1PlusHolderDiffeo I(d) M α) (he : Ergodic f μ)
    (hv : μ ≪ (μH[(d : ℝ)] : Measure M)) (h : RatesRealized d μ f r)
    (ha : StrictAnti r) (hn : ∀ i, r i ≠ 0) : ∑ i, r i = 0 := by
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) TX(d,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) TX(d,M) := ⟨g, hg.continuous, hg'⟩
  let T := f.toHomeomorph.toMeasurableEquiv
  have hi := h.inverse (T := T) ha he f.holder.1 f.holder_symm.1
  have hp := h.pesin_entropy f he hv ha hn
  have hm := hi.pesin_entropy (pesinInverse f) (Ergodic.symm (e := T) he) hv
    (inverse_rates_strict ha) (fun i => neg_ne_zero.mpr (hn i.rev))
  apply sum_of_balance
  exact EReal.coe_eq_coe_iff.mp
    (hp.symm.trans ((ksEntropy_symm (T := T) he.toMeasurePreserving).symm.trans hm))

end Simple

variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    [IsRiemannianManifold I(3) M] {α a c : ℝ} {μ : Measure M} [IsProbabilityMeasure μ]

/-- The base data for the center graph follow from two positive rates
and absolute continuity of the invariant probability. -/
theorem center_base_of_volume (f : C1PlusHolderDiffeo I(3) M α) (he : Ergodic f μ)
    (hv : μ ≪ (μH[(3 : ℝ)] : Measure M)) (hc : 0 < c) (ha : c < a)
    (hfast : ∀ᵐ x ∂μ, a ∈ exponentsAt I(3) f x)
    (hcenter : ∀ᵐ x ∂μ, c ∈ exponentsAt I(3) f x) :
    RatesRealized 3 μ f (centerBaseRates a c) ∧ ksEntropy μ f = ((a+c : ℝ) : EReal) := by
  have ha' := hc.trans ha
  obtain ⟨_, s, hs, hslow⟩ := negative_exponent_of_volume f he hv
    (hfast.mono fun _ hx => ⟨a, hx, ha'⟩)
  let r : Fin 3 → ℝ := ![a, c, s]
  have hr : RatesRealized 3 μ f r := by
    refine (ratesRealized_iff_exponentsAt f he).mpr fun i => ?_
    fin_cases i
    · exact hfast
    · exact hcenter
    · exact hslow
  have hdec : StrictAnti r := by
    rw [Fin.strictAnti_iff_succ_lt]
    intro i
    fin_cases i
    · exact ha
    · exact hs.trans hc
  have hn : ∀ i, r i ≠ 0 := by
    intro i
    fin_cases i
    · exact ha'.ne'
    · exact hc.ne'
    · exact hs.ne
  have hsum := hr.sum_zero_of_volume f he hv hdec hn
  rw [Fin.sum_univ_three] at hsum
  change a + c + s = 0 at hsum
  have hslow' : s = -(a+c) := by linarith
  refine ⟨?_, ?_⟩
  · change RatesRealized 3 μ f ![a, c, -(a+c)]
    rw [← hslow']
    exact hr
  · refine (hr.pesin_entropy f he hv hdec hn).trans (congrArg (fun z : ℝ => (z : EReal)) ?_)
    rw [Finset.sum_filter, Fin.sum_univ_three]
    change (if 0 < a then a else 0) + (if 0 < c then c else 0) +
      (if 0 < s then s else 0) = a + c
    simp [ha', hc, hs.not_gt]

end LedrappierYoung
