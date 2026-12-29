import PesinBridge.WindowTower
import PesinBridge.RateWindow
import PesinBridge.GraphBallWindow

/-!
# Dimension gain from prediction on an orbit segment

At time j one can use the initial graph observation together with the
current base atom. A test of mean D at vertical rate c earns D(1/c-1/s)
dimensions when the base cylinders shrink at rate s. No assumption is
made about the dimensions of conditional measures.
-/

open MeasureTheory MeasurableSpace Metric Set Filter
open scoped ENNReal NNReal
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalCylinder
open SmoothDynamics.GraphDimension SmoothDynamics.TransverseDimension

namespace InvariantGraphs

variable {X Y Z : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {a : X → Y} {f : X ≃ X}
    {φ : X → Z} {p : Z → X} {K : ℝ≥0} {c s D d q : ℝ}

/-- On each observed ball, exponential weights admit a conditional
majorant which is constant on each successor atom. -/
def LocalLossTest (μ : Measure X) [IsProbabilityMeasure μ] (f : X ≃ X) (a : X → Y)
    (φ : X → Z) (c D : ℝ) : Prop :=
  ∃ W : X → ℝ, Measurable W ∧ Integrable W μ ∧ D ≤ (∫ x, W x ∂μ) ∧
    ∀ᶠ j : ℕ in atTop, ∀ z : Z, ∀ᵐ x ∂μ, ∃ u : Y → ℝ≥0∞,
      (∀ y, φ y ∈ closedBall z (Real.exp (-c * j)) →
        a (f^[j] y) = a (f^[j] x) →
          ENNReal.ofReal (Real.exp (W (f^[j] y))) ≤ u (a (f^[j+1] y))) ∧
      (∫⁻ y, u (a (f^[j+1] y)) ∂law μ (a ∘ f^[j]) x) ≤ 1

theorem LocalLossTest.dimension (h : LocalLossTest μ f a φ c D)
    (he : Ergodic f μ) (ha : Measurable a)
    (hi : mY.comap a ≤ (mY.comap a).comap f)
    (hφ : Measurable φ) (hp : LipschitzWith K p) (hid : Function.LeftInverse p φ)
    (hc : 0 < c) (hcs : c < s) (hq : q < (1/c - 1/s) * D)
    (hd : ∀ᵐ x ∂μ, LowerExponent (fun r => μ.real (closedBall x r)) d)
    (hdiam : ∃ E : ℕ → Set X, (∀ N, MeasurableSet (E N)) ∧
      (∀ᵐ x ∂μ, ∃ N, x ∈ E N) ∧ ∀ N, ∀ x ∈ E N, ∀ n ≥ N,
        atom f a x n ⊆ closedBall x (Real.exp (-s * n))) :
    ENNReal.ofReal (d + q) ≤ lowerHD (μ.map φ) := by
  obtain ⟨W, hW, hint, hw, hmaj⟩ := h
  obtain ⟨E, hE, hcov, hsize⟩ := hdiam
  let m := windowStart c s
  have ht : Tendsto m atTop atTop := tendsto_windowStart hc hcs
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hmaj
  let B (n : ℕ) (y : X) := ∏ j ∈ Finset.Ico (m n) n, Real.exp (W (f^[j] y))
  let G (n : ℕ) := (⋃ l ≤ m n, E l) ∩ {y | Real.exp (q*c*n) ≤ B n y}
  let U (N : ℕ) := ⋂ n ≥ N, if J ≤ m n then G n else ∅
  have hf := he.toMeasurePreserving.measurable
  have hm (N : ℕ) : MeasurableSet (U N) := by
    refine .iInter fun n => .iInter fun _ => ?_
    split
    · exact (MeasurableSet.iUnion fun l => .iUnion fun _ => hE l).inter (measurableSet_le measurable_const
        (Finset.measurable_prod _ fun j _ => (hW.comp (hf.iterate j)).exp))
    · exact MeasurableSet.empty
  have hcov' : ∀ᵐ x ∂μ, ∃ N, x ∈ U N := by
    filter_upwards [hcov, ae_exp_window he hint hw hc hcs] with x hx hx'
    obtain ⟨l, hl⟩ := hx
    obtain ⟨N, hN⟩ := eventually_atTop.mp (((ht.eventually (eventually_ge_atTop l)).and
      (ht.eventually (eventually_ge_atTop J))).and (hx' q hq))
    refine ⟨N, mem_iInter₂.mpr fun n hn => ?_⟩
    rw [ite_eq_left (hN n hn).1.2]
    exact ⟨mem_iUnion₂.mpr ⟨l, (hN n hn).1.1, hl⟩, (hN n hn).2⟩
  have hu {N n : ℕ} (hn : N ≤ n) {x : X} (hx : x ∈ U N) : J ≤ m n ∧ x ∈ G n := by
    have hh := mem_iInter₂.mp hx n hn
    split at hh
    · exact ⟨by assumption, hh⟩
    · contradiction
  apply lowerHD_graph_of_window (C := 1 + K) hφ hc hd (by positivity) hm hcov'
  intro N n hn x hx
  let r := Real.exp (-c * n)
  let S := (φ ⁻¹' closedBall (φ x) r) ∩ U N
  let T := closedBall x ((1 + K) * r)
  let w (j : ℕ) (y : X) := ENNReal.ofReal (Real.exp (W (f^[j] y)))
  have hS : MeasurableSet S := (hφ measurableSet_closedBall).inter (hm N)
  have hT : MeasurableSet T := measurableSet_closedBall
  have hmass : ENNReal.ofReal (Real.exp (q*c*n)) * μ S ≤ μ T := by
    apply window_mass_le (A := fun j => a ∘ f^[j]) (w := w) hS hT
      (fun j => ha.comp (hf.iterate j)) _
      (fun j => (hW.comp (hf.iterate j)).exp.ennreal_ofReal) (windowStart_le hc hcs n)
    · intro j hj hj'
      filter_upwards [hJ j (le_trans (hu hn hx).1 hj) (φ x)] with z hz
      obtain ⟨u, hub, hui⟩ := hz
      refine ⟨u, fun y hy => hub y (closedBall_subset_closedBall ?_ hy.1), hui⟩
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hj'.le)
        (neg_nonpos.mpr hc.le))
    · intro y hy z hz
      obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.mp (hu hn hy.2).2.1
      have hz' := hsize l y hyl (m n) hl hz
      have h₁ : dist z y ≤ r := (mem_closedBall.mp hz').trans (exp_windowStart_le hc hcs n)
      have h₂ := hp.dist_le_mul (φ y) (φ x)
      rw [hid y, hid x] at h₂
      unfold T
      rw [mem_closedBall, add_mul, one_mul]
      exact (dist_triangle _ y _).trans (add_le_add h₁
        (h₂.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy.1) K.coe_nonneg)))
    · intro y hy
      have hby : Real.exp (q*c*n) ≤ B n y := (hu hn hy.2).2.2
      apply le_trans (ENNReal.ofReal_le_ofReal hby)
      unfold B w
      rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    · intro j
      rw [Function.iterate_succ', ← Function.comp_assoc, ← MeasurableSpace.comap_comp,
        ← MeasurableSpace.comap_comp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hi
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hmass
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  change μ.real S ≤ Real.exp (-q*c*n) * μ.real T
  rw [neg_mul, neg_mul, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)]
  exact hreal

end InvariantGraphs
