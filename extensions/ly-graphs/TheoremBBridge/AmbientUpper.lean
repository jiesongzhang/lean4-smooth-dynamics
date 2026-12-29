import TheoremBBridge.AmbientManifold
import TheoremBBridge.AmbientJoint
import TheoremBExact

/-!
# Bounds for ambient Hausdorff dimension with a centre

The lower bound is the sum of the two terminal conditional dimensions.
The upper bound adds the multiplicity of the zero exponent. Both apply
to one measure before any comparison with a factor measure.
-/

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


/-- Lower and upper dimensions are ordered with these two conventions
for the admissible covering sets. -/
theorem lowerHD_le_measureDimH {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] : lowerHD μ ≤ measureDimH μ := by
  refine le_trans ?_ (measureLowerDimH_le_measureDimH μ)
  exact le_iInf₂ fun _ hs => lowerHD_le_dimH (pos_iff_ne_zero.mpr hs)

/-- Bounds in terms of the two specified tangent flags. -/
theorem UnstableFlag.center_bounds (G : UnstableFlag μ T U lam W q L δ)
    (H : UnstableFlag μ T.symm D ρ E r A ε)
    (S : TangentSpectrum μ T U lam W) (R : TangentSpectrum μ T.symm D ρ E)
    (ht : Ergodic T μ) (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    (hh : ChartHolder d T α) :
    ∃ m, CenterRank d μ T m ∧ ENNReal.ofReal (δ q + ε r) ≤ lowerHD μ ∧
      lowerHD μ ≤ measureDimH μ ∧ measureDimH μ ≤ ENNReal.ofReal (δ q + ε r + m) := by
  have hlow := G.lower_sum H S R ht hf hi hh
  have hle := lowerHD_le_measureDimH μ
  by_cases hn : NoZeroRate d μ T
  · have he := (G.exact_sum H S R ht hf hi hh hn).2.1
    exact ⟨0, hn.centerRank (T := T), hlow, hle, by simpa using he.le⟩
  have ht' := Ergodic.symm (e := T) ht
  have hn' : ¬ NoZeroRate d μ T.symm := fun h => hn (h.symm ht' hi hf)
  have hh' := hh.inverse hf hi
  obtain ⟨⟨m, hm, hp⟩, hQ⟩ := center_geometry ht hf hi hh hn
  have hP := (center_geometry ht' hi hf hh' hn').2
  obtain ⟨_, hL⟩ := smooth_lipschitz hf
  obtain ⟨_, hJ⟩ := smooth_lipschitz hi
  exact ⟨m, hm, hlow, hle, patch_upper hp hP hQ ht ht' hL hJ
    (G.terminal_cost S ht hf hi hh hn) (H.terminal_cost R ht' hi hf hh' hn')⟩

theorem UnstableFlag.upper_sum (G : UnstableFlag μ T U lam W q L δ)
    (H : UnstableFlag μ T.symm D ρ E r A ε)
    (S : TangentSpectrum μ T U lam W) (R : TangentSpectrum μ T.symm D ρ E)
    (ht : Ergodic T μ) (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    (hh : ChartHolder d T α)
    {m : ℕ} (hm : CenterRank d μ T m) :
    measureDimH μ ≤ ENNReal.ofReal (δ q + ε r + m) := by
  obtain ⟨n, hn, _, _, hu⟩ := G.center_bounds H S R ht hf hi hh
  rw [hm.unique hn]
  exact hu

/-- No splitting, partition, sign or multiplicity is supplied as an
assumption. The dimension and the rank come from the derivative. -/
theorem general_ambient_dimension (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    (hh : ChartHolder d T α) :
    ∃ (k l q r : ℕ) (lam : Fin k → ℝ) (ρ : Fin l → ℝ) (U D : Set X)
      (W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x))
      (E : ∀ x : X, Fin l → Submodule ℝ (TangentSpace I(d) x))
      (L A : ℕ → Label X) (δ ε : ℕ → ℝ),
      TangentSpectrum μ T U lam W ∧ TangentSpectrum μ T.symm D ρ E ∧
      UnstableFlag μ T U lam W q L δ ∧ UnstableFlag μ T.symm D ρ E r A ε ∧
      ∃ m, CenterRank d μ T m ∧ ENNReal.ofReal (δ q + ε r) ≤ lowerHD μ ∧
        lowerHD μ ≤ measureDimH μ ∧ measureDimH μ ≤ ENNReal.ofReal (δ q + ε r + m) := by
  obtain ⟨⟨_, _, _, _, _, _, _, S, G⟩, ⟨_, _, _, _, _, _, _, R, H⟩, _⟩ :=
    ledrappier_young_two_sided_general ht hf hi hh
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, S, R, G, H,
    G.center_bounds H S R ht hf hi hh⟩

end LedrappierYoung
