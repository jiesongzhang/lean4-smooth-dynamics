import TheoremBBridge.AmbientUpper
import TheoremBBridge.AmbientPointwise

/-!
# Simultaneous bounds on pointwise and Hausdorff dimensions

All small radii are included in the two pointwise limits. The graph
dimension and both conditional dimensions use the original metric.
-/

open MeasureTheory Filter
open scoped Topology

namespace InvariantGraphs.TwoSided.Counting

theorem TerminalCost.nonneg {X : Type} [MetricSpace X] [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X ≃ X} {d : ℝ} (H : TerminalCost μ T d) : 0 ≤ d := by
  obtain ⟨A, _, _, _, _, _, h⟩ := H
  obtain ⟨x, hx⟩ := h.exists
  let : IsProbabilityMeasure (A.law μ x) := by unfold Label.law; infer_instance
  apply ge_of_tendsto hx.2
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  exact div_nonneg_of_nonpos (Real.log_nonpos measureReal_nonneg measureReal_le_one)
    (Real.log_neg hr.1 hr.2).le

end InvariantGraphs.TwoSided.Counting

open ErgodicTheory.Multifractal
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

theorem UnstableFlag.local_bounds (G : UnstableFlag μ T U lam W q L δ)
    (H : UnstableFlag μ T.symm D ρ E r A ε)
    (S : TangentSpectrum μ T U lam W) (R : TangentSpectrum μ T.symm D ρ E)
    (ht : Ergodic T μ) (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    (hh : ChartHolder d T α) :
    ∃ m, CenterRank d μ T m ∧ PointwiseBounds μ (δ q + ε r) (δ q + ε r + m) := by
  have hlow := G.lower_sum H S R ht hf hi hh
  by_cases hn : NoZeroRate d μ T
  · refine ⟨0, hn.centerRank (T := T), ?_⟩
    rw [Nat.cast_zero, add_zero]
    exact PointwiseBounds.of_exact hlow (G.exact_sum H S R ht hf hi hh hn).1
  have ht' := Ergodic.symm (e := T) ht
  have hn' : ¬ NoZeroRate d μ T.symm := fun h => hn (h.symm ht' hi hf)
  have hh' := hh.inverse hf hi
  obtain ⟨⟨m, hm, hp⟩, hQ⟩ := center_geometry ht hf hi hh hn
  have hP := (center_geometry ht' hi hf hh' hn').2
  obtain ⟨_, hL⟩ := smooth_lipschitz hf
  obtain ⟨_, hJ⟩ := smooth_lipschitz hi
  obtain ⟨_, _, _, _, χ, _, hS, hpos, hψ, hb, hχ, hC, h⟩ := patch_test hp hP hQ ht hL hJ
  have hu := G.terminal_cost S ht hf hi hh hn
  have hs := H.terminal_cost R ht' hi hf hh' hn'
  refine ⟨m, hm, PointwiseBounds.of_estimate hlow ?_⟩
  intro b hb'
  obtain ⟨a, h₁, h₂⟩ := exists_between hb'
  have hmass := h.mass hS hψ hb ht ht' hχ hu hs h₁
  filter_upwards [spread_mass ht hJ hS hpos hC hmass] with x hx
  obtain ⟨c, hc, he⟩ := hx
  exact pointwise_upper hχ h₂
    ((add_nonneg (add_nonneg hu.nonneg hs.nonneg) (Nat.cast_nonneg _)).trans hb'.le) hc he

/-- Both terminal conditional dimensions and the centre multiplicity
are obtained from the derivative on the given manifold. -/
theorem general_pointwise_dimension (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    (hh : ChartHolder d T α) :
    ∃ (k l q r : ℕ) (lam : Fin k → ℝ) (ρ : Fin l → ℝ) (U D : Set X)
      (W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x))
      (E : ∀ x : X, Fin l → Submodule ℝ (TangentSpace I(d) x))
      (L A : ℕ → Label X) (δ ε : ℕ → ℝ),
      TangentSpectrum μ T U lam W ∧ TangentSpectrum μ T.symm D ρ E ∧
      UnstableFlag μ T U lam W q L δ ∧ UnstableFlag μ T.symm D ρ E r A ε ∧
      ∃ m, CenterRank d μ T m ∧ ENNReal.ofReal (δ q + ε r) ≤ lowerHD μ ∧
        lowerHD μ ≤ measureDimH μ ∧ measureDimH μ ≤ ENNReal.ofReal (δ q + ε r + m) ∧
        PointwiseBounds μ (δ q + ε r) (δ q + ε r + m) := by
  obtain ⟨⟨_, _, _, _, _, _, _, S, G⟩, ⟨_, _, _, _, _, _, _, R, H⟩, _⟩ :=
    ledrappier_young_two_sided_general ht hf hi hh
  obtain ⟨m, hm, h⟩ := G.local_bounds H S R ht hf hi hh
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, S, R, G, H, m, hm,
    G.lower_sum H S R ht hf hi hh, lowerHD_le_measureDimH μ,
    G.upper_sum H S R ht hf hi hh hm, h⟩

end LedrappierYoung
