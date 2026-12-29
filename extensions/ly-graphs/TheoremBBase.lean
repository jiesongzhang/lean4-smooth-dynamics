import TheoremBGeneral
import TheoremBBridge.AmbientLower
import TheoremBBridge.CenterRates

/-!
# Both gains in the lower bound over a hyperbolic base

Here the extension is allowed to have zero Lyapunov exponents.
We use local addition on the base and only the ambient lower bound
on the extension. Subtracting two lower bounds would not suffice.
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

theorem TangentComparison.lower_over_hyperbolic
    (hP : TangentComparison n d F T P) (hQ : TangentComparison n d F.symm T.symm Q)
    (he : Ergodic F ν) (ht : Ergodic T μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hu : ChartHolder n F β) (hb : ChartHolder d T α)
    (hn' : NoZeroRate d μ T) :
    ENNReal.ofReal (P.up.δ P.q + Q.up.δ Q.q) ≤ lowerHD ν ∧
    InvariantGraphs.LedrappierYoung.Exact μ (P.base.δ P.q + Q.base.δ Q.q) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, S, R, G, H, J, _, _, _, hd, _, _, hd'⟩ := hP
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, S', R', G', H', J', _, _, _, hv, _, _, hv'⟩ := hQ
  rw [hd, hv, hd', hv']
  simp only [J.last, J'.last]
  exact ⟨G.lower_sum G' S S' he hF hFi hu, H.exact_sum H' R R' ht hf hfi hb hn'⟩

/-- The sum bound only requires hyperbolicity downstairs. The lifted
measure is allowed to have a center of any dimension. -/
theorem theoremB_base_hyperbolic (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj) (hfac : Function.Semiconj proj F T)
    (hu : ChartHolder n F β) (hb : ChartHolder d T α) (hn : NoZeroRate d μ T) :
    ∃ (P : FactorFlag ν μ F.toEquiv T.toEquiv proj)
      (Q : FactorFlag ν μ F.symm.toEquiv T.symm.toEquiv proj),
      TangentComparison n d F T P ∧ TangentComparison n d F.symm T.symm Q ∧
      (∀ i, 1 ≤ i → i ≤ P.q → 0 ≤ P.defect i) ∧ P.defect P.q = 0 ∧
      (∀ i, 1 ≤ i → i ≤ Q.q → 0 ≤ Q.defect i) ∧ Q.defect Q.q = 0 ∧
      InvariantGraphs.LedrappierYoung.Exact μ (P.base.δ P.q + Q.base.δ Q.q) ∧
      lowerHD μ + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain ≤ lowerHD ν ∧
      (lowerHD ν = lowerHD μ →
        P.relative = 0 ∧ (∀ i, 1 ≤ i → i ≤ P.q → P.up.h i = P.base.h i) ∧
        (∀ i, 1 ≤ i → i ≤ Q.q → Q.up.h i = Q.base.h i)) := by
  obtain ⟨P, Q, hP, hQ, ha, ha', hv, hv', _, hh, _⟩ :=
    theoremB_general he hp hF hFi hf hfi hproj hfac hu hb
  have ht := hp.ergodic_of_ergodic_semiconj he T.measurable hfac
  obtain ⟨hl, hm⟩ := hP.lower_over_hyperbolic hQ he ht hF hFi hf hfi hu hb hn
  refine ⟨P, Q, hP, hQ, ha, ha', hv, hv', hm, ?_, hh⟩
  have hpos : 0 ≤ P.base.δ P.q + Q.base.δ Q.q := by
    obtain ⟨x, hx⟩ := hm.1.exists
    apply ge_of_tendsto hx.2
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    exact div_nonneg_of_nonpos (Real.log_nonpos measureReal_nonneg measureReal_le_one)
      (Real.log_neg hr.1 hr.2).le
  rw [lowerHD_eq_measureLowerDimH (ν := μ), hm.2.2, ← ENNReal.ofReal_add hpos P.gain_nonneg,
    ← ENNReal.ofReal_add (add_nonneg hpos P.gain_nonneg) Q.gain_nonneg,
    ← P.dimension_identity, ← Q.dimension_identity]
  refine le_of_eq_of_le ?_ hl
  congr 1
  ring

end LedrappierYoung
