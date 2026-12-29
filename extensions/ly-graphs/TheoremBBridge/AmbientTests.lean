import TheoremBBridge.AmbientComparison

/-!
# Geometric tests for one-sided overlap

The plaque estimate uses a neighbourhood of each typical centre.
The word estimate uses a uniform coefficient on a positive patch chosen
inside any given positive set. The test time is fixed before the word
length tends to infinity.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {p : Block X} {S E : Set X} {A : Label X} {a b s : ℝ}

/-- Local expansion of pairs on a plaque. The cost is charged at the far
endpoint of the centre trajectory. -/
def PlaqueExpansion (μ : Measure X) (T : X ≃ X) (A : Label X) (a : ℝ) : Prop :=
  ∃ (W : Set X) (C : X → ℝ), MeasurableSet W ∧ (∀ᵐ x ∂μ, x ∈ W) ∧ Measurable C ∧
    ∀ m : ℕ, ∀ᵐ x ∂μ, ∃ U ∈ 𝓝 x, ∀ y ∈ W ∩ U, ∀ z ∈ W ∩ U,
      A.l y = A.l x → A.l z = A.l x →
        dist z y ≤ C (T^[m] x) * scale (-a) m * dist (T^[m] z) (T^[m] y)

/-- For two points sharing a finite forward observation, expansion at
time m is bounded by a mild exponential plus a small terminal error. -/
def WordGrowth (μ : Measure X) (T : X ≃ X) (b : ℝ) : Prop :=
  ∀ S : Set X, MeasurableSet S → 0 < μ S → ∃ (p : Block X) (D : Set X) (C s : ℝ),
    D ⊆ S ∧ MeasurableSet D ∧ 0 < μ D ∧ 0 < C ∧ 0 < s ∧
    ∀ m : ℕ, ∀ᶠ n in atTop, ∀ x ∈ D, ∀ y, Names T p.read n x y →
      dist (T^[m] x) (T^[m] y) ≤ C * scale b m * dist x y + scale (-s) n

/-- The intermediate form supplied by an adaptive countable grid. -/
def GridGrowth {I : Type} (T : X ≃ X) (w : X → I) (Y : Set X) (C : X → ℝ)
    (b s c : ℝ) : Prop :=
  ∀ x ∈ Y, ∀ y, ∀ n : ℕ, Names T w n x y → ∀ m ≤ n,
    dist (T^[m] x) (T^[m] y) ≤ C x * scale b m * dist x y +
      C x * scale c m * scale (-s) n

omit [MetricSpace X] in
theorem positive_cost_piece {Y : Set X} {C : X → ℝ} (hS : MeasurableSet S) (hs : 0 < μ S)
    (hY : MeasurableSet Y) (hy : ∀ᵐ x ∂μ, x ∈ Y) (hC : Measurable C) :
    ∃ (E : Set X) (K : ℝ), E ⊆ S ∧ MeasurableSet E ∧ 0 < μ E ∧ 0 < K ∧
      ∀ x ∈ E, x ∈ Y ∧ C x ≤ K := by
  let D (k : ℕ) := Y ∩ {x | C x ≤ (k : ℝ)+1}
  have hh : ∀ᵐ x ∂μ, x ∈ S → ∃ k, x ∈ D k := by
    filter_upwards [hy] with x hx _
    obtain ⟨k, hk⟩ := exists_nat_gt (C x)
    exact ⟨k,hx,hk.le.trans (le_add_of_nonneg_right zero_le_one)⟩
  obtain ⟨k,hk⟩ := positive_member hs D hh
  exact ⟨S ∩ D k, k+1, inter_subset_left,
    hS.inter (hY.inter (measurableSet_le hC measurable_const)), hk, by positivity,
    fun _ hx => hx.2⟩

variable [IsProbabilityMeasure μ]

theorem GridGrowth.word {I : Type} [MeasurableSpace I] [StandardBorelSpace I] [Countable I]
    {w : X → I} {Y : Set X} {C : X → ℝ} {c : ℝ} (H : GridGrowth T w Y C b s c)
    (ht : Ergodic T μ) (hT : Measurable T.symm)
    (hw : Measurable w) (hbr : BoundedBranches T.symm w)
    (hY : MeasurableSet Y) (hy : ∀ᵐ x ∂μ, x ∈ Y) (hC : Measurable C) (hs : 0 < s) :
    WordGrowth μ T b := by
  intro S hS hs'
  obtain ⟨E, K, hES, hE, he, hK, hbound⟩ := positive_cost_piece hS hs' hY hy hC
  obtain ⟨p, _, _, D, hDE, hD, hd, hname⟩ := finite_history (T := T.symm) hT ht hw hbr hE he
  refine ⟨p, D, K, s/8, hDE.trans hES, hD, hd, hK, by positivity, ?_⟩
  intro m
  have hcost := mul_pos (mul_pos hK (scale_pos c m)) (Real.exp_pos s)
  filter_upwards [hname, eventually_ge_atTop (4*m), eventually_mul_scale_lt hcost
    (show -s/4 < -(s/8) by linarith only [hs])] with n hn hn' hh x hx y he
  obtain ⟨hxY, hxC⟩ := hbound x (hDE hx)
  have hg := H x hxY y _ (hn x hx y he) m (by omega)
  refine hg.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxC (scale_pos _ _).le)
      dist_nonneg) ?_)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxC (scale_pos _ _).le)
    (scale_pos _ _).le).trans (le_trans ?_ hh.le)
  rw [mul_assoc (K * _)]
  apply mul_le_mul_of_nonneg_left _ (mul_pos hK (scale_pos _ _)).le
  have h : (n : ℝ) ≤ 4 * ((n/4 : ℕ) : ℝ) + 4 := by
    exact_mod_cast (show n ≤ 4 * (n/4) + 4 by omega)
  rw [scale, scale, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h hs.le]

end InvariantGraphs.TwoSided.Counting
