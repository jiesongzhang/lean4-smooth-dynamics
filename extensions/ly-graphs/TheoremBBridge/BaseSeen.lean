import TheoremBBridge.AmbientRelativeBase
import TheoremBBridge.AmbientLower

/-!
# Two-sided mass of the observations visible on the base

The patch and the symbols do not depend on the small testing exponent.
Each of the two radii may have a different multiplicative constant.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {p : Block X} {S E : Set X} {A B : Label X}
    {a b s χ d e : ℝ} {L J : ℝ≥0}

variable [IsProbabilityMeasure μ] [CompactSpace X] [BorelSpace X]

omit [CompactSpace X] [BorelSpace X] in
theorem BaseSeen.zero (ht : Measurable T) (hi : Measurable T.symm) :
    BaseSeen μ ht hi 0 0 := by
  let P : Block X := ⟨Unit, inferInstance, inferInstance, inferInstance,
    fun _ => (), measurable_const⟩
  intro E hE he
  refine ⟨E, P, P, 1, .refl _, hE, he, one_pos, ?_⟩
  intro χ _ _ b hb
  simp only [add_zero, zero_mul] at hb
  have hrate := hasRate_const (show (0 : ℝ) < 1 from one_pos)
  exact .of_forall fun _ _ => (rate_le_scale hrate hb).mono fun n hn =>
    (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one).trans (measureReal_le_one.trans hn)

theorem PlaqueExpansion.seen {a' b' : ℝ}
    (H : PlaqueExpansion μ T A a) (H' : PlaqueExpansion μ T.symm B a')
    (G : WordGrowth μ T b) (G' : WordGrowth μ T.symm b')
    (hab : b < a) (hab' : b' < a') (ht : Ergodic T μ) (hi : Ergodic T.symm μ)
    (hl : LipschitzWith L T) (hj : LipschitzWith J T.symm)
    (hd : ∀ᵐ x ∂μ, HasLocalDimension (A.law μ x) x d)
    (he : ∀ᵐ x ∂μ, HasLocalDimension (B.law μ x) x e) :
    BaseSeen μ ht.measurable hi.measurable d e := by
  intro E hE hμ
  obtain ⟨p, U, s, hU, hu, hu', hs, h₁⟩ := H.overlap G hab ht hl hE hμ
  obtain ⟨q, V, t, hV, hv, hv', htv, h₂⟩ := H'.overlap G' hab' hi hj hu hu'
  refine ⟨V, p, q, min s t, hV.trans hU, hv, hv', lt_min hs htv, ?_⟩
  intro χ hχ h b₀ hb₀
  obtain ⟨_, h₃, h₄⟩ := h₁ V hV χ (h.trans (min_le_left _ _))
  obtain ⟨_, h₅, h₆⟩ := h₂ V (Subset.refl V) χ (h.trans (min_le_right _ _))
  filter_upwards [h₄.upper hv, h₆.upper hv, hd, he] with x hu₀ hv₀ hx hy hxV
  have hr := (loss_rate.mul (HasExponent.hasRate hx hχ h₃)).mul
    (loss_rate.mul (HasExponent.hasRate hy hχ h₅))
  simp only [zero_add, ← add_mul] at hr
  filter_upwards [hu₀ hxV, hv₀ hxV, rate_le_scale hr hb₀] with n h₇ h₈ hn
  exact (mul_le_mul h₇ h₈ measureReal_nonneg
    (mul_nonneg (loss_pos n).le measureReal_nonneg)).trans hn

end InvariantGraphs.TwoSided.Counting


open MeasureTheory Filter Set Bundle Manifold ErgodicTheory.Entropy
open InvariantGraphs (Label)
open InvariantGraphs.TwoSided.Counting
open SmoothDynamics.GraphDimension SmoothDynamics.Frame
open scoped ENNReal NNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} {α : ℝ}
    {k l q r : ℕ} {U D : Set X} {lam : Fin k → ℝ} {ρ : Fin l → ℝ}
    {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    {E : ∀ x : X, Fin l → Submodule ℝ (TangentSpace I(d) x)}
    {L A : ℕ → Label X} {δ ε : ℕ → ℝ}

omit [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X] in
private theorem nonempty_flag (G : UnstableFlag μ T U lam W q L δ)
    (hp : ksEntropy μ T ≠ 0) : q ≠ 0 := by
  rintro rfl
  exact hp (G.endpoint.symm.trans EReal.coe_zero)

theorem UnstableFlag.seen (G : UnstableFlag μ T U lam W q L δ)
    (H : UnstableFlag μ T.symm D ρ E r A ε)
    (S : TangentSpectrum μ T U lam W) (R : TangentSpectrum μ T.symm D ρ E)
    (ht : Ergodic T μ) (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    (hh : ChartHolder d T α) :
    BaseSeen μ (T := T.toEquiv) T.measurable T.symm.measurable (δ q) (ε r) := by
  have hks := ksEntropy_symm (T := T) ht.toMeasurePreserving
  by_cases hz : ksEntropy μ T = 0
  · rw [G.dimension_zero_of_entropy_zero hz, H.dimension_zero_of_entropy_zero (hks.trans hz)]
    exact BaseSeen.zero _ _
  have ht' := Ergodic.symm (e := T) ht
  obtain ⟨⟨a,ha,hu⟩, hq⟩ := G.ambient_tests S ht hf hi hh (nonempty_flag G hz)
  obtain ⟨⟨b,hb,hs⟩, hp⟩ := H.ambient_tests R ht' hi hf (hh.inverse hf hi)
    (nonempty_flag H (fun he => hz (hks.symm.trans he)))
  obtain ⟨_, hL⟩ := smooth_lipschitz hf
  obtain ⟨_, hJ⟩ := smooth_lipschitz hi
  exact hu.seen hs (hp _ (half_pos ha)) (hq _ (half_pos hb))
    (half_lt_self ha) (half_lt_self hb) ht ht' hL hJ G.profile.terminal_dimension
    H.profile.terminal_dimension

end LedrappierYoung
