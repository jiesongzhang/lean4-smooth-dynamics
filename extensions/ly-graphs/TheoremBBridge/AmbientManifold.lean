import TheoremBBridge.AmbientRank

/-!
# Two geometric estimates at an actual zero exponent

The same regular splitting supplies the centre test and the one-sided
word test. Their parameters can be chosen independently.
-/

open Metric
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

/-- The coordinate used in the centre test has the intrinsic rank. -/
theorem center_geometry (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    (hh : ChartHolder d T α) (hn : ¬ NoZeroRate d μ T) :
    (∃ m, CenterRank d μ T m ∧ CenterPatch μ T.toEquiv m) ∧
    ∀ b > 0, WordGrowth μ T.toEquiv.symm b := by
  obtain ⟨e, _, _, patches⟩ := choose_metric_patches (d := d) (X := X)
  obtain ⟨_, rates, E, rank, Y, R⟩ := derivative_splitting e ht hf hi
  have S := R.tangent_spectrum hf hi
  obtain ⟨i, hi₀⟩ : ∃ i, rates i = 0 := by
    by_contra! h
    exact hn (S.noZeroRate_iff.mpr h)
  have hslow : ∀ j > i, rates j < 0 := fun _ h => (R.strict h).trans_eq hi₀
  obtain ⟨_, _, t, _, hc, hl, hg⟩ :=
    faster_interval (i := i) (lam := rates) (fun _ hj => R.strict hj)
  have hfast : ∀ j < i, t < rates j := fun j hj => by
    linarith only [hl, (hc j (Finset.mem_Iio.mpr hj)).1]
  obtain ⟨D, _, _, _, _, u, hP, hF, hu, hball⟩ :=
    Atlas.manifold_atlas patches hi (hh.inverse hf hi)
  obtain ⟨K, hK⟩ := generator_bound e hf hi
  rw [← inverse_generator e hf hi] at hF
  obtain ⟨L, _, _, p, _, _, hL, hN, hl, hj', hk, P', F'⟩ :=
    R.ambient_data hf.continuous hi.continuous hK hP hF hu hball
  have hb (x : X) (_ : x ∈ Y) : closedBall x (min u 1) ⊆ D x :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans (hball x)
  constructor
  · refine ⟨rank {i}, ?_, R.center_patch ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
      (min_le_right _ _) hb hf.continuous hi.continuous i hi₀ hfast hslow hg⟩
    filter_upwards [R.full] with x hx
    refine ⟨tangentBand e x (E i x), ?_, ?_⟩
    · rw [rank_tangentBand, R.singleton_rank hx]
    intro v
    have h := (S.rates x hx).test i v
    rw [hi₀, neg_zero] at h
    exact h
  intro b hb'
  exact R.neutral_word_growth ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
    (min_le_right _ _) hb hL hl hj' i hi₀.ge hfast hslow hg hb'

end LedrappierYoung
