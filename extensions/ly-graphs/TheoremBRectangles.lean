import TheoremBBridge.Rectangles
import TheoremBBridge.LocalTrace
import TheoremBBridge.FastProjection
import ConditionalDimension

/-!
# Theorem B with geometric hypotheses for the exact equality

The two terminal labels may be defined independently of the observation
used to measure balls. Only their local traces must agree with the past
and future on a conull set. A flag of length zero uses the point partition.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.LocalDimension SmoothDynamics.ConditionalPlaques
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal

namespace InvariantGraphs

section OneSpace

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X}
    {q : ℕ} {χ : ℕ → ℝ}

namespace FactorProfile

/-- Level zero has no prescribed label in a profile. Its conditional
measures are point masses under the point partition. -/
def terminalLabel (P : FactorProfile μ T q χ) : Label X :=
  if q = 0 then ⟨X, inferInstance, inferInstance, id, measurable_id⟩ else P.label q

theorem terminal_dimension (P : FactorProfile μ T q χ) :
    ∀ᵐ x ∂μ, HasLocalDimension (P.terminalLabel.law μ x) x (P.δ q) := by
  by_cases h : q = 0
  · subst q
    rw [P.δ_zero]
    let A : Label X := ⟨X, inferInstance, inferInstance, id, measurable_id⟩
    filter_upwards [ae_same_label (μ := μ) A.meas] with x hx
    have hm : ∀ᶠ r in 𝓝[>] (0 : ℝ), (P.terminalLabel.law μ x).real (ball x r) = 1 := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have he : ball x r =ᵐ[law μ A.l x] univ := by
        filter_upwards [hx] with y (hy : y = x)
        exact iff_of_true (hy.symm ▸ mem_ball_self hr) (mem_univ y)
      change (law μ A.l x).real (ball x r) = 1
      rw [measureReal_congr he, probReal_univ]
    refine ⟨hm.mono fun _ hr => zero_lt_one.trans_eq hr.symm, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hm] with r hr
    rw [hr, Real.log_one, zero_div]
  · simpa only [terminalLabel, ite_eq_right h] using P.dim q (Nat.one_le_iff_ne_zero.mpr h) le_rfl

end FactorProfile

namespace TwoSided

variable {A B : Label X} {d e : ℝ}

/-- A local identification of two label partitions. The radius can
depend on the point and no global refinement is required. -/
def SameGerm {Y : Type} (μ : Measure X) (S : Set X) (L : Label X) (a : X → Y) : Prop :=
  ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ S, dist x y < r →
    (L.l x = L.l y ↔ a x = a y)

/-- A finite observation and two sequences of coarsenings of its
forward and backward words, including time zero. The joint cells
approximate balls on S. All conditions are expressed using sets, names
and distances, without any comparison of conditional masses. -/
def Coding (μ : Measure X) (T : X ≃ X) (A B : Label X) : Prop :=
  ∃ (p : Block X) (U V : ℕ → Block X) (S : Set X) (c : ℝ),
    0 < c ∧ (∀ᵐ x ∂μ, x ∈ S) ∧
    SameGerm μ S A (past T p.read) ∧ SameGerm μ S B (past T.symm p.read) ∧
    (∀ n x y, (∀ j : ℕ, j ≤ n → p.read (T^[j] x) = p.read (T^[j] y)) →
      (U n).read x = (U n).read y) ∧
    (∀ n x y, (∀ j : ℕ, j ≤ n → p.read (T.symm^[j] x) = p.read (T.symm^[j] y)) →
      (V n).read x = (V n).read y) ∧
    ∀ᵐ x ∂μ, FitsAt S x (fun n => (U n).cell x ∩ (V n).cell x) c

variable [BorelSpace X] [SecondCountableTopology X]

/-- The local product dimension identity follows from the coding. -/
theorem Coding.exact (H : Coding μ T A B) (ht : Ergodic T μ)
    (hd : ∀ᵐ x ∂μ, HasLocalDimension (A.law μ x) x d)
    (he : ∀ᵐ x ∂μ, HasLocalDimension (B.law μ x) x e) :
    InvariantGraphs.LedrappierYoung.Exact μ (d + e) := by
  obtain ⟨p, U, V, S, c, hc, hS, hA, hB, hU, hV, hf⟩ := H
  have hi := GeometricBound.inverse_measurable ht.measurable
  have hd' := transfer (M := PartitionBridge.pastLabel T hi p.meas) hS hA hd
  have he' := transfer (M := PartitionBridge.pastLabel T.symm ht.measurable p.meas) hS hB he
  have h₁ (n : ℕ) : (U n).Coarser (centeredWord ht.measurable p.meas n) :=
    fun x y h => hU n x y fun j hj => congrFun h ⟨j, Nat.lt_succ_of_le hj⟩
  have h₂ (n : ℕ) : (V n).Coarser (centeredWord hi p.meas n) :=
    fun x y h => hV n x y fun j hj => congrFun h ⟨j, Nat.lt_succ_of_le hj⟩
  have h := dimension_sum ht hi p.meas h₁ h₂ hc hS hf hd' he'
  exact ⟨h, dimensions_of_exact h⟩

end TwoSided
end OneSpace

open TwoSided

variable {M N : Type} [MetricSpace M] [MetricSpace N]
    [MeasurableSpace M] [MeasurableSpace N] [StandardBorelSpace M] [StandardBorelSpace N]
    [BorelSpace M] [BorelSpace N] [SecondCountableTopology M] [SecondCountableTopology N]
    {m : Measure M} {ν : Measure N} [IsProbabilityMeasure m] [IsProbabilityMeasure ν]
    {π : N → M} {F : N ≃ N} {f : M ≃ M}

/-- Both probabilities are exact dimensional and both gains add.
Only ergodicity upstairs is required. The two codings may have different
alphabets, rates and conull sets. -/
theorem theoremB_rectangles (P : FactorFlag ν m F f π) (Q : FactorFlag ν m F.symm f.symm π)
    (hF : Ergodic F ν)
    (hu : Coding ν F P.up.terminalLabel Q.up.terminalLabel)
    (hb : Coding m f P.base.terminalLabel Q.base.terminalLabel) :
    LedrappierYoung.Exact ν (P.up.δ P.q + Q.up.δ Q.q) ∧
    LedrappierYoung.Exact m (P.base.δ P.q + Q.base.δ Q.q) ∧
    measureDimH ν = measureDimH m + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain := by
  have hf := P.factor.ergodic_of_ergodic_semiconj hF P.base_inv.measurable P.intertwines
  have hν := hu.exact hF P.up.terminal_dimension Q.up.terminal_dimension
  have hm := hb.exact hf P.base.terminal_dimension Q.base.terminal_dimension
  exact ⟨hν, hm, (theoremB_exact P Q hν.1 hm.1).1⟩

end InvariantGraphs
