import TheoremBBase
import TheoremBBridge.AmbientUpper

/-!
# The two gains with a neutral error term

Compare the same two pairs of flags on the extension and its factor.
The sum of the gains controls the dimension difference from both
sides. Only the neutral multiplicity downstairs enters the lower
estimate. Only the multiplicity upstairs enters the upper estimate.
-/

open ErgodicTheory.Multifractal InvariantGraphs.TwoSided.Counting
open MeasureTheory Filter Set Bundle Manifold ErgodicTheory.Entropy
open InvariantGraphs SmoothDynamics.Frame SmoothDynamics.LocalDimension
open scoped ENNReal NNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {n d : ℕ} {Y X : Type}
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [ChartedSpace V(n) Y] [IsManifold I(n) 1 Y] [RiemannianBundle TX(n,Y)]
    [IsContinuousRiemannianBundle V(n) TX(n,Y)] [IsRiemannianManifold I(n) Y]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {F : Y ≃ᵐ Y} {T : X ≃ᵐ X} {proj : Y → X} {α β : ℝ}

variable {P : FactorFlag ν μ F.toEquiv T.toEquiv proj}
    {Q : FactorFlag ν μ F.symm.toEquiv T.symm.toEquiv proj}

private theorem terminal_nonneg {Z : Type} [MetricSpace Z] [MeasurableSpace Z]
    [StandardBorelSpace Z] {η : Measure Z} [IsProbabilityMeasure η] {g : Z ≃ Z}
    {q : ℕ} {χ : ℕ → ℝ} (A : FactorProfile η g q χ) : 0 ≤ A.δ q := by
  by_cases hq : q = 0
  · subst q
    exact A.δ_zero.symm.le
  obtain ⟨x, hx⟩ := (A.dim q (Nat.one_le_iff_ne_zero.mpr hq) le_rfl).exists
  unfold InvariantGraphs.Label.law at hx
  apply ge_of_tendsto hx.2
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  exact div_nonneg_of_nonpos (Real.log_nonpos measureReal_nonneg measureReal_le_one)
    (Real.log_neg hr.1 hr.2).le

/-- Both the lower and the upper measure dimension are controlled.
The statement keeps the two neutral multiplicities separate. -/
theorem TangentComparison.neutral_bounds
    (hP : TangentComparison n d F T P) (hQ : TangentComparison n d F.symm T.symm Q)
    (he : Ergodic F ν) (ht : Ergodic T μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hu : ChartHolder n F β) (hb : ChartHolder d T α)
    : ∃ m k : ℕ, CenterRank d μ T m ∧ CenterRank n ν F k ∧
      measureDimH μ + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain ≤ lowerHD ν + m ∧
      measureDimH ν ≤ lowerHD μ + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain + k := by
  have hbase := add_nonneg (terminal_nonneg P.base) (terminal_nonneg Q.base)
  have hup := add_nonneg (terminal_nonneg P.up) (terminal_nonneg Q.up)
  have heq : ENNReal.ofReal (P.up.δ P.q + Q.up.δ Q.q) =
      ENNReal.ofReal (P.base.δ P.q + Q.base.δ Q.q) +
        ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain := by
    rw [← ENNReal.ofReal_add hbase P.gain_nonneg,
      ← ENNReal.ofReal_add (add_nonneg hbase P.gain_nonneg) Q.gain_nonneg,
      ← P.dimension_identity, ← Q.dimension_identity]
    congr 1
    ring
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, S, R, G, H, J, _, _, _, hd, _, _, hd'⟩ := hP
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, S', R', G', H', J', _, _, _, hv, _, _, hv'⟩ := hQ
  obtain ⟨m, hm, h₁, _, h₂⟩ := H.center_bounds H' R R' ht hf hfi hb
  obtain ⟨k, hk, h₃, _, h₄⟩ := G.center_bounds G' S S' he hF hFi hu
  rw [hd, hv, hd', hv'] at heq
  rw [hd, hv] at hup
  rw [hd', hv'] at hbase
  simp only [J.last, J'.last] at heq hbase
  rw [ENNReal.ofReal_add hbase (Nat.cast_nonneg m), ENNReal.ofReal_natCast] at h₂
  rw [ENNReal.ofReal_add hup (Nat.cast_nonneg k), ENNReal.ofReal_natCast, heq] at h₄
  refine ⟨m, k, hm, hk, ?_, h₄.trans (by gcongr)⟩
  refine le_trans (add_le_add_left (add_le_add_left h₂ _) _) ?_
  rw [heq] at h₃
  exact le_trans (le_of_eq (by ac_rfl)) (add_le_add_left h₃ (m : ℝ≥0∞))

/-- A rank-sensitive supplement to Theorem B. In particular when
the base rank is zero the two gains can be added in the lower bound. -/
theorem theoremB_neutral (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj) (hfac : Function.Semiconj proj F T)
    (hu : ChartHolder n F β) (hb : ChartHolder d T α) :
    ∃ (P : FactorFlag ν μ F.toEquiv T.toEquiv proj)
      (Q : FactorFlag ν μ F.symm.toEquiv T.symm.toEquiv proj),
      TangentComparison n d F T P ∧ TangentComparison n d F.symm T.symm Q ∧
      (∀ i, 1 ≤ i → i ≤ P.q → 0 ≤ P.defect i) ∧ P.defect P.q = 0 ∧
      (∀ i, 1 ≤ i → i ≤ Q.q → 0 ≤ Q.defect i) ∧ Q.defect Q.q = 0 ∧
      lowerHD μ + ENNReal.ofReal (max P.gain Q.gain) ≤ lowerHD ν ∧
      ∃ m k : ℕ, CenterRank d μ T m ∧ CenterRank n ν F k ∧
        measureDimH μ + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain ≤ lowerHD ν + m ∧
        measureDimH ν ≤ lowerHD μ + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain + k := by
  obtain ⟨P, Q, hP, hQ, ha, ha', hv, hv', hdim, _⟩ :=
    theoremB_general he hp hF hFi hf hfi hproj hfac hu hb
  have ht := hp.ergodic_of_ergodic_semiconj he T.measurable hfac
  exact ⟨P, Q, hP, hQ, ha, ha', hv, hv', hdim, hP.neutral_bounds hQ he ht hF hFi hf hfi hu hb⟩

end LedrappierYoung
