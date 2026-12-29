import TheoremBBridge.RelativeLocalLower
import TheoremBBridge.RelativeLocalUpper
import TheoremBBridge.RelativeSlope
import TheoremBRelative

/-!
# Ball estimates before taking logarithms

The empty-list case follows from the Lipschitz factor inequality
because all four terminal dimensions then vanish. For nonempty
lists use both projected word tests on the same radii.
-/

open Metric
open ErgodicTheory
open InvariantGraphs.SpectralOrder InvariantGraphs.LedrappierYoung
open ErgodicTheory.Multifractal InvariantGraphs.TwoSided.Counting
open MeasureTheory Filter Set Bundle Manifold ErgodicTheory.Entropy
open InvariantGraphs SmoothDynamics.Frame SmoothDynamics.LocalDimension
open scoped Topology ENNReal NNReal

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

omit [IsContinuousRiemannianBundle V(n) TX(n,Y)] [IsRiemannianManifold I(n) Y]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X] in
theorem TangentComparison.gain_zero (hP : TangentComparison n d F T P)
    (ha : ksEntropy ν F = 0) (hb : ksEntropy μ T = 0) : P.gain = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, G, H, J, _, _, _, hδ, _, _, hε⟩ := hP
  simp only [← P.dimension_identity, hδ, hε, J.last, G.dimension_zero_of_entropy_zero ha,
    H.dimension_zero_of_entropy_zero hb, sub_zero]

private theorem empty_ks {Z : Type} [MetricSpace Z] [MeasurableSpace Z] [StandardBorelSpace Z]
    {η : Measure Z} [IsProbabilityMeasure η] {g : Z ≃ Z}
    {q : ℕ} {χ : ℕ → ℝ} (A : FactorProfile η g q χ) (h : q = 0) :
    ksEntropy η g = 0 := by
  subst q
  rw [← A.endpoint, A.h_zero, EReal.coe_zero]

omit [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X] in
private theorem TangentComparison.terminal_tests (hP : TangentComparison n d F T P)
    (he : Ergodic F ν)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hu : ChartHolder n F β) (hq : P.q ≠ 0) :
    (∃ a > 0, PlaqueExpansion ν F.toEquiv P.up.terminalLabel a) ∧
      ∀ b > 0, WordGrowth ν F.toEquiv.symm b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, S, _, G, _, _, _, hl, _⟩ := hP
  have h := G.ambient_tests S he hF hFi hu hq
  have hterm : P.up.terminalLabel = G.profile.terminalLabel := by
    rw [FactorProfile.terminalLabel, FactorProfile.terminalLabel,hl]
    rfl
  rw [hterm]
  exact h

theorem TangentComparison.upper_ball (hP : TangentComparison n d F T P)
    (hQ : TangentComparison n d F.symm T.symm Q)
    (he : Ergodic F ν)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hu : ChartHolder n F β) (hb : ChartHolder d T α)
    (hn : ¬ NoZeroRate n ν F) :
    ∀ e < P.gain + Q.gain, ∀ᵐ y ∂ν, ∃ K > 0, ∀ᶠ r in 𝓝[>] (0:ℝ),
      ν.real (ball y r) ≤ μ.real (ball (proj y) (K*r)) * r ^ e := by
  have hks := TwoSided.ksEntropy_symm (T := F) he.toMeasurePreserving
  have hkt := TwoSided.ksEntropy_symm (T := T) P.base_inv
  have hzero : P.gain + Q.gain = 0 → ∀ e < P.gain + Q.gain, ∀ᵐ y ∂ν, ∃ K > 0,
      ∀ᶠ r in 𝓝[>] (0:ℝ),
        ν.real (ball y r) ≤ μ.real (ball (proj y) (K*r)) * r ^ e := by
    intro hz e he
    rw [hz] at he
    refine .of_forall fun y => ⟨P.L+1, by positivity, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with r hr
    have hs : ball y r ⊆ proj ⁻¹' ball (proj y) ((P.L+1)*r) := by
      intro z hz
      apply mem_ball.mpr
      exact (P.lip.dist_le_mul_of_le (mem_ball.mp hz).le).trans_lt
        (mul_lt_mul_of_pos_right (lt_add_one _) hr.1)
    apply le_trans _ (le_mul_of_one_le_right measureReal_nonneg
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2.le he.le))
    rw [measureReal_def, measureReal_def, ← P.factor.measure_preimage measurableSet_ball.nullMeasurableSet]
    exact measureReal_mono hs
  by_cases hq : P.q = 0
  · apply hzero
    have hu₀ := empty_ks P.up hq
    have hb₀ := empty_ks P.base hq
    rw [empty_gain P hq, hQ.gain_zero (hks.trans hu₀) (hkt.trans hb₀), add_zero]
  by_cases hr : Q.q = 0
  · apply hzero
    have hu₀ := empty_ks Q.up hr
    have hb₀ := empty_ks Q.base hr
    rw [empty_gain Q hr, hP.gain_zero (hks.symm.trans hu₀) (hkt.symm.trans hb₀), add_zero]
  have he' := Ergodic.symm (e := F) he
  have hn' : ¬ NoZeroRate n ν F.symm := fun h => hn (h.symm he' hFi hF)
  have hD := hP.projected_cost he hF hFi hf hfi hu hb hn hq
  have hE := hQ.projected_cost he' hFi hF hfi hf (hu.inverse hF hFi) (hb.inverse hf hfi) hn' hr
  obtain ⟨⟨a,ha,h₁⟩,hQ'⟩ := hP.terminal_tests he hF hFi hu hq
  obtain ⟨⟨b,hb',h₂⟩,hP'⟩ := hQ.terminal_tests he' hFi hF (hu.inverse hF hFi) hr
  obtain ⟨_,hL⟩ := smooth_lipschitz hF
  obtain ⟨_,hJ⟩ := smooth_lipschitz hFi
  obtain ⟨_,_,_,patches⟩ := choose_metric_patches (d:=d) (X:=X)
  obtain ⟨_,_,_,_,_,_,P₀,_,hu₀,hball⟩ := Atlas.manifold_atlas patches hfi (hb.inverse hf hfi)
  obtain ⟨_,_,_,_,hl,j⟩ := P₀.embedding hu₀ hball
  have hm := HasMesh.of_bilipschitz hl j (isCompact_range hl.continuous).isBounded
  rw [← P.dimension_identity, ← Q.dimension_identity]
  exact relative_mass_upper h₁ h₂ (hP' _ (half_pos ha)) (hQ' _ (half_pos hb'))
    (half_lt_self ha) (half_lt_self hb') he he' hL hJ P.factor P.lip hD hE hm
    P.up.terminal_dimension Q.up.terminal_dimension P.base.terminal_dimension Q.base.terminal_dimension

end LedrappierYoung
