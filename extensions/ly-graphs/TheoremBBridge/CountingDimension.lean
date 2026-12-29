import TheoremBBridge.CountingProduct
import TheoremBRectangles

/-!
# Theorem B from transversality of long names

On each regular patch, two small balls which contain a common forward
name and a common backward name must have nearby centers. The witnesses
in a ball can differ for the two names. No word coarsenings, inscribed
ambient balls in cylinders, or independence hypotheses are required.

The motivation is the counting method in L. Barreira, Y. Pesin and
J. Schmeling, *Dimension and product structure of hyperbolic measures*
(1999). Here the count of names in a patch is replaced by an integral
weighted by ratios of observed probabilities. Deriving the geometric
hypothesis from arbitrary nonuniform hyperbolicity is a separate step.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.Subordinate SmoothDynamics.ConditionalPlaques
open SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal

namespace InvariantGraphs
namespace TwoSided

open Counting

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X}
    {A B : Label X} {S : Set X} {d e : ℝ}

/-- Agreement of the finite names at times zero through n. -/
def Names {I : Type} (T : X ≃ X) (p : X → I) (n : ℕ) (x y : X) : Prop :=
  ∀ j : ℕ, j ≤ n → p (T^[j] x) = p (T^[j] y)

/-- On a single regular patch S, shared forward and backward names in
r-neighborhoods force the centers within s, where r and s have the same
exponential rate. Past and future must represent the two terminal labels
locally on a conull set G. The patch S itself can have small measure. -/
def TransversePatch (μ : Measure X) (T : X ≃ X) (A B : Label X) (S : Set X) : Prop :=
  MeasurableSet S ∧ ∃ (p : Block X) (G : Set X) (χ : ℝ) (r s : ℕ → ℝ),
    (∀ᵐ x ∂μ, x ∈ G) ∧ SameGerm μ G A (past T p.read) ∧
    SameGerm μ G B (past T.symm p.read) ∧
    0 < χ ∧ HasRate r (-χ) ∧ HasRate s (-χ) ∧
    ∀ᶠ n in atTop, TransverseAt S (r n) (s n)
      (Names T p.read n) (Names T.symm p.read n)

/-- The observation, rates and onset of transversality may vary over
the countably many regular patches. -/
def TransverseCoding (μ : Measure X) (T : X ≃ X) (A B : Label X) : Prop :=
  ∃ S : ℕ → Set X, (∀ᵐ x ∂μ, ∃ k, x ∈ S k) ∧ ∀ k, TransversePatch μ T A B (S k)

variable [BorelSpace X] [SecondCountableTopology X]

theorem TransversePatch.dimension (H : TransversePatch μ T A B S) (ht : Ergodic T μ)
    (hd : ∀ᵐ x ∂μ, HasLocalDimension (A.law μ x) x d)
    (he : ∀ᵐ x ∂μ, HasLocalDimension (B.law μ x) x e) :
    ∀ᵐ x ∂μ, x ∈ S → HasLocalDimension μ x (d + e) := by
  obtain ⟨hS, p, G, χ, r, s, hG, hA, hB, hχ, hr, hs, h⟩ := H
  have hi := GeometricBound.inverse_measurable ht.measurable
  have hinv : Ergodic T.symm μ := Ergodic.symm (e := ⟨T, ht.measurable, hi⟩) ht
  have hd' := transfer (M := PartitionBridge.pastLabel T hi p.meas) hG hA hd
  have he' := transfer (M := PartitionBridge.pastLabel T.symm ht.measurable p.meas) hG hB he
  have HC : Transverse S (centeredWord ht.measurable p.meas)
      (centeredWord hi p.meas) r s := by
    filter_upwards [h] with n hn
    intro x hx z hz hf hg
    apply hn x hx z hz
    · obtain ⟨u, hu, hux, v, hv, hvz, huv⟩ := hf
      exact ⟨u, hu, hux, v, hv, hvz, fun j hj => congrFun huv ⟨j, Nat.lt_succ_of_le hj⟩⟩
    obtain ⟨u, hu, hux, v, hv, hvz, huv⟩ := hg
    exact ⟨u, hu, hux, v, hv, hvz, fun j hj => congrFun huv ⟨j, Nat.lt_succ_of_le hj⟩⟩
  exact HC.dimension (A := PartitionBridge.pastLabel T hi p.meas)
    (B := PartitionBridge.pastLabel T.symm ht.measurable p.meas) hS hχ hr hs
    (centeredWord_le_future hi p.meas) (centeredWord_le_future ht.measurable p.meas)
    (centeredWord_rates ht hi p.meas) (centeredWord_rates hinv ht.measurable p.meas) hd' he'

/-- The local and both Hausdorff dimensions agree with the sum of the
conditional dimensions. -/
theorem TransverseCoding.exact (H : TransverseCoding μ T A B) (ht : Ergodic T μ)
    (hd : ∀ᵐ x ∂μ, HasLocalDimension (A.law μ x) x d)
    (he : ∀ᵐ x ∂μ, HasLocalDimension (B.law μ x) x e) :
    InvariantGraphs.LedrappierYoung.Exact μ (d + e) := by
  obtain ⟨S, hS, H⟩ := H
  have h : ∀ᵐ x ∂μ, HasLocalDimension μ x (d + e) := by
    filter_upwards [hS, ae_all_iff.mpr fun k => (H k).dimension ht hd he] with x hx hl
    obtain ⟨k, hk⟩ := hx
    exact hl k hk
  exact ⟨h, dimensions_of_exact h⟩

end TwoSided

open TwoSided

variable {M N : Type} [MetricSpace M] [MetricSpace N]
    [MeasurableSpace M] [MeasurableSpace N] [StandardBorelSpace M] [StandardBorelSpace N]
    [BorelSpace M] [BorelSpace N] [SecondCountableTopology M] [SecondCountableTopology N]
    {m : Measure M} {ν : Measure N} [IsProbabilityMeasure m] [IsProbabilityMeasure ν]
    {π : N → M} {F : N ≃ N} {f : M ≃ M}

/-- Theorem B under local transversality of long forward and backward names.
The base and extension may have different alphabets, scales and patches. -/
theorem theoremB_counting (P : FactorFlag ν m F f π) (Q : FactorFlag ν m F.symm f.symm π)
    (hF : Ergodic F ν)
    (hu : TransverseCoding ν F P.up.terminalLabel Q.up.terminalLabel)
    (hb : TransverseCoding m f P.base.terminalLabel Q.base.terminalLabel) :
    LedrappierYoung.Exact ν (P.up.δ P.q + Q.up.δ Q.q) ∧
    LedrappierYoung.Exact m (P.base.δ P.q + Q.base.δ Q.q) ∧
    measureDimH ν = measureDimH m + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain := by
  have hf := P.factor.ergodic_of_ergodic_semiconj hF P.base_inv.measurable P.intertwines
  have hν := hu.exact hF P.up.terminal_dimension Q.up.terminal_dimension
  have hm := hb.exact hf P.base.terminal_dimension Q.base.terminal_dimension
  exact ⟨hν, hm, (theoremB_exact P Q hν.1 hm.1).1⟩

end InvariantGraphs
