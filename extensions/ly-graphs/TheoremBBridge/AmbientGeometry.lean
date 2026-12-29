import TheoremBBridge.AmbientGrowth
import TheoremBBridge.AmbientPlaque
import TheoremBBridge.TangentDirection

/-!
# The two tests supplied by one regular splitting

The slowest positive exponent yields expansion on the terminal plaque.
The last nonnegative exponent, possibly zero, supplies word estimates
in the other time direction. Neither construction requires a specified
multiplicity or a compatibility hypothesis on two systems of charts.
-/

open MeasureTheory Metric Set Filter ErgodicTheory Bundle Manifold
open InvariantGraphs InvariantGraphs.TwoSided InvariantGraphs.TwoSided.Counting
open SmoothDynamics.FastLeaves SmoothDynamics.Subordinate SmoothDynamics.Frame
open scoped Matrix.Norms.L2Operator NNReal

namespace LedrappierYoung

open Recurrent

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {d k : ℕ} {U : Set X}
    {lam : Fin k → ℝ} {a : ℝ} {A : Label X}


private theorem faster_gap {k : ℕ} {lam : Fin k → ℝ} (h : StrictAnti lam) (i : Fin k) :
    ∃ t > lam i, ∀ j < i, t < lam j := by
  obtain ⟨c, σ, l, _, hc, hl, ht⟩ :=
    faster_interval (i := i) (lam := lam) (fun _ hj => h hj)
  exact ⟨l, ht, fun j hj => by
    linarith only [hl, (hc j (Finset.mem_Iio.mpr hj)).1]⟩

private theorem last_nonnegative {k : ℕ} {lam : Fin k → ℝ} (hp : ∃ i, 0 < lam i) :
    ∃ i, 0 ≤ lam i ∧ ∀ j > i, lam j < 0 := by
  classical
  let S := Finset.univ.filter fun i => 0 ≤ lam i
  obtain ⟨i, hi⟩ := hp
  have hs : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.le⟩⟩
  refine ⟨S.max' hs, (Finset.mem_filter.mp (S.max'_mem hs)).2, ?_⟩
  intro j hj
  exact lt_of_not_ge fun h => hj.not_ge (S.le_max' j (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, h⟩))

noncomputable section

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    {T : X ≃ᵐ X} {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]


private theorem growth_of_minimum (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α)
    (hmin : ∀ᵐ x ∂μ, IsLeast
      ({c | ∃ v : TangentSpace I(d) x, v ≠ 0 ∧
        SmoothDynamics.GrowthTransport.HasRate (tangentNorm d T x v) c} ∩ Ioi 0) a)
    (ha : FastPartition μ T.toEquiv a A) :
    (∃ b > 0, PlaqueExpansion μ T.toEquiv A b) ∧
      ∀ b > 0, WordGrowth μ T.toEquiv.symm b := by
  obtain ⟨e, _, _, patches⟩ := choose_metric_patches (d := d) (X := X)
  obtain ⟨_, rates, _, _, Y, R⟩ := derivative_splitting e ht hf hi
  have S := R.tangent_spectrum hf hi
  obtain ⟨x, hx, hx'⟩ := (S.full.and hmin).exists
  have hs : IsLeast (range rates ∩ Ioi 0) a := by
    obtain ⟨v, hv, hv'⟩ := hx'.1.1
    obtain ⟨i, hi'⟩ := (S.rates x hx).forward v hv
    refine ⟨⟨⟨i, tendsto_nhds_unique hi'.2 hv'.2⟩, hx'.1.2⟩, ?_⟩
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    obtain ⟨w, hw, hw', _⟩ := (S.rates x hx).realized j
    exact hx'.2 ⟨⟨w, hw, hw'⟩, hj⟩
  obtain ⟨j, hj⟩ := hs.1.1
  have hp : ∃ i, 0 < rates i := ⟨j, hj.symm ▸ hs.1.2⟩
  obtain ⟨D, _, _, _, _, u, hP, hF, hu, hball⟩ :=
    Atlas.manifold_atlas patches hi (hh.inverse hf hi)
  obtain ⟨K, hK⟩ := generator_bound e hf hi
  rw [← inverse_generator e hf hi] at hF
  obtain ⟨L, _, _, p, _, _, hL, hN, hl, hj', hk, P', F'⟩ :=
    R.ambient_data hf.continuous hi.continuous hK hP hF hu hball
  have hb (x : X) (_ : x ∈ Y) : closedBall x (min u 1) ⊆ D x :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans (hball x)
  constructor
  · obtain ⟨t, htj, htf⟩ := faster_gap R.strict j
    have hj₀ : 0 < rates j := hj.symm ▸ hs.1.2
    let τ := rates j / 2
    have hτ : 0 < τ := half_pos hj₀
    have hτj : τ < rates j := half_lt_self hj₀
    obtain ⟨b, hτb, hbj⟩ := exists_between hτj
    have hslow (l) (hl : l > j) : rates l < τ := by
      have hle : rates l ≤ 0 := le_of_not_gt fun h =>
        (R.strict hl).not_ge (hj.trans_le (hs.2 ⟨mem_range_self _, h⟩))
      exact hle.trans_lt hτ
    have h := R.leaf_lipschitz ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
      (min_le_right _ _) hb j hj₀ htf hslow htj hτb hbj hτ
    refine ⟨b, hτ.trans hτb, h.expands ht.toMeasurePreserving hL hi.continuous ?_ ?_ ha⟩
    · exact hτj.trans_eq hj
    · exact hτj.trans_eq hj
  · intro b h
    obtain ⟨l, hnonneg, hslow⟩ := last_nonnegative hp
    obtain ⟨t, htj, htf⟩ := faster_gap R.strict l
    exact R.neutral_word_growth ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
      (min_le_right _ _) hb hL hl hj' l hnonneg htf hslow htj h

variable {q : ℕ} {L : ℕ → Label X} {δ : ℕ → ℝ}

/-- The construction uses the prescribed flag only through its terminal
label, a fast partition at the least positive exponent. -/
theorem UnstableFlag.ambient_tests (G : UnstableFlag μ T U lam W q L δ)
    (S : TangentSpectrum μ T U lam W) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {α : ℝ} (hh : ChartHolder d T α) (hq : q ≠ 0) :
    (∃ b > 0, PlaqueExpansion μ T.toEquiv G.profile.terminalLabel b) ∧
      ∀ b > 0, WordGrowth μ T.toEquiv.symm b := by
  let j : Fin k := ⟨q-1, by have := G.length; omega⟩
  have hj : j.val + 1 = q := by simp only [j]; omega
  have hp := (G.positive j).mpr (by omega)
  have hterm : G.profile.terminalLabel = L (j.val+1) := by
    rw [FactorProfile.terminalLabel, ite_eq_right hq, hj]
    rfl
  rw [hterm]
  refine growth_of_minimum ht hf hi hh ?_ (G.intrinsic j hp).1
  filter_upwards [S.full] with x hx
  obtain ⟨v, hv, hr, _⟩ := (S.rates x hx).realized j
  refine ⟨⟨⟨v, hv, hr⟩, hp⟩, ?_⟩
  rintro t ⟨⟨w, hw, hw'⟩, hpos⟩
  obtain ⟨l, hl⟩ := (S.rates x hx).forward w hw
  have he : t = lam l := tendsto_nhds_unique hw'.2 hl.2
  have hl' := (G.positive l).mp ((show 0 < t from hpos).trans_eq he)
  exact (S.decreasing.antitone (show l ≤ j from Fin.le_def.mpr (by omega))).trans_eq he.symm


end
end LedrappierYoung
