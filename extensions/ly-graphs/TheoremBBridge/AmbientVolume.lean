import TheoremBBridge.AmbientSeen
import Mathlib.Probability.ConditionalProbability

/-!
# Incidence with a continuous centre coordinate

Equip the two observations with independent copies of the original
measure. Use normalized Euclidean volume for a third coordinate. The
extra factor in the mass comparison is the radius to the power of the
dimension of this coordinate.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting


local notation "V(" m ")" => EuclideanSpace ℝ (Fin m)

variable {X : Type} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
    {T : X ≃ X} {μ : Measure X} [IsProbabilityMeasure μ] {S : Set X} {m : ℕ}

/-- A reference probability, including the case of a zero-dimensional space. -/
theorem reference (m : ℕ) :
    ∃ (ν : Measure V(m)) (c : ℝ), IsProbabilityMeasure ν ∧ 0 < c ∧
      ∀ x : V(m), ‖x‖ ≤ 4 → ∀ r : ℝ, 0 < r → r ≤ 1 → ν.real (ball x r) = c * r ^ m := by
  let σ : Measure V(m) := volume
  let U := ball (0 : V(m)) 6
  have h₁ : 0 < σ U := measure_ball_pos σ _ (by norm_num : (0:ℝ) < 6)
  have h₂ : σ U < ∞ := measure_ball_lt_top
  have h₃ : 0 < σ (ball (0 : V(m)) 1) := measure_ball_pos σ _ zero_lt_one
  refine ⟨ProbabilityTheory.cond σ U, (σ U).toReal⁻¹ * (σ (ball 0 1)).toReal,
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite h₁.ne' h₂.ne,
    mul_pos (inv_pos.mpr (ENNReal.toReal_pos h₁.ne' h₂.ne))
      (ENNReal.toReal_pos h₃.ne' measure_ball_lt_top.ne), ?_⟩
  intro x hx r hr hr'
  have hsub : ball x r ⊆ U := by
    intro z hz
    rw [← dist_zero_right] at hx
    exact mem_ball.mpr (by linarith only [mem_ball.mp hz, hx, hr', dist_triangle z x 0])
  rw [measureReal_def, ProbabilityTheory.cond_apply measurableSet_ball,
    inter_eq_self_of_subset_right hsub, Measure.addHaar_ball_of_pos σ x hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Pairs of matches suffice after specifying one centre coordinate. -/
def CenterTest (T : X ≃ X) (S : Set X) (P Q : Block X)
    (f : X → V(m)) (χ C : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ x ∈ S, ∀ z ∈ S,
    Match S (scale (-χ) n) (Names T P.read n) x z →
    Match S (scale (-χ) n) (Names T.symm Q.read n) x z →
    dist (f z) (f x) < 2 * scale (-χ) n → dist z x < C * scale (-χ) n

variable {P Q : Block X} {f : X → V(m)} {χ C : ℝ}

theorem CenterTest.volume (H : CenterTest T S P Q f χ C)
    (hS : MeasurableSet S) (hf : Measurable f) (hb : ∀ x ∈ S, ‖f x‖ ≤ 4)
    (ht : Measurable T) (hi : Measurable T.symm) (hχ : 0 < χ) :
    ∃ c > 0, ∀ᵐ x ∂μ, x ∈ S → ∀ᶠ n in atTop,
      μ.real (seen S (centeredWord ht P.meas n) (scale (-χ) n) x) *
      μ.real (seen S (centeredWord hi Q.meas n) (scale (-χ) n) x) *
      (c * scale (-χ) n ^ m) ≤ loss n * μ.real (ball x (C * scale (-χ) n)) := by
  obtain ⟨ν, c, hν, hc, hball⟩ := reference m
  let r := scale (-χ)
  let A n := seen S (centeredWord ht P.meas n) (r n)
  let B n := seen S (centeredWord hi Q.meas n) (r n)
  let Y := (X × X) × V(m)
  let R (n : ℕ) (x : X) : Set Y := (A n x ×ˢ B n x) ×ˢ ball (f x) (r n)
  have HI : Incidence (I := fun _ => Unit) S (fun _ _ => ()) (fun _ _ => ())
      R (fun _ => 0) (fun n => C * r n) := by
    refine ⟨hS, fun _ => measurable_const, fun _ => measurable_const, ?_,
      .of_forall fun _ _ _ _ _ hd => (dist_nonneg.not_gt hd).elim, ?_⟩
    · intro n
      have h₁ : Measurable fun t : X × Y => (t.1, t.2.1.1) :=
        measurable_fst.prodMk (measurable_fst.comp (measurable_fst.comp measurable_snd))
      have h₂ : Measurable fun t : X × Y => (t.1, t.2.1.2) :=
        measurable_fst.prodMk (measurable_snd.comp (measurable_fst.comp measurable_snd))
      have h₃ : Measurable fun t : X × Y => dist t.2.2 (f t.1) :=
        (measurable_snd.comp measurable_snd).dist (hf.comp measurable_fst)
      exact ((h₁ (seen_joint S (centeredWord ht P.meas n) (r n))).inter
        (h₂ (seen_joint S (centeredWord hi Q.meas n) (r n)))).inter
        (measurableSet_lt h₃ measurable_const)
    filter_upwards [H] with n hn x hx z hz y hy hy'
    refine hn x hx z hz ?_ ?_ ?_
    · obtain ⟨u, hu, hux, v, hv, hvz, huv⟩ := match_seen hy.1.1 hy'.1.1
      exact ⟨u, hu, hux, v, hv, hvz, fun j hj => congrFun huv ⟨j, Nat.lt_succ_of_le hj⟩⟩
    · obtain ⟨u, hu, hux, v, hv, hvz, huv⟩ := match_seen hy.1.2 hy'.1.2
      exact ⟨u, hu, hux, v, hv, hvz, fun j hj => congrFun huv ⟨j, Nat.lt_succ_of_le hj⟩⟩
    change dist _ _ < 2 * r n
    linarith only [mem_ball.mp hy.2, mem_ball.mp hy'.2, dist_triangle_left (f z) (f x) y.2]
  refine ⟨c, hc, ?_⟩
  filter_upwards [HI.upper (σ := μ) (τ := (μ.prod μ).prod ν)] with x hx hxs
  filter_upwards [hx hxs, ((scale_rate (-χ)).tendsto_zero
    (neg_lt_zero.mpr hχ)).eventually_le_const zero_lt_one] with n hn h
  rw [← hball _ (hb x hxs) _ (scale_pos _ _) h]
  simpa only [R, A, B, r, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul] using hn

end InvariantGraphs.TwoSided.Counting
