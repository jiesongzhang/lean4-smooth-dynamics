module

public import Billiards.RestartAnalyticNormals
public import Billiards.RestartAnalyticMotion
public import Billiards.RestartAnalyticReturn

/-!
# The analytic obstruction

These versions use only local analytic defining functions with nonzero
differential on a compact strictly convex oval. The secant family, its
analytic dependence and its grazing limits have been constructed from
this data.
-/

@[expose] public section

noncomputable section
namespace Billiards.AnalyticObstruction.AnalyticBoundary

open Billiards.Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {O : Oval E} {V : Set E} (h : AnalyticBoundary O) (L : Segment O)
  (hV : V.Finite) (unit : ∀ v ∈ V, ‖v‖ = 1) (trans : ∀ v ∈ V, L.S.transverse v)

include h hV unit trans

/-- The initial physical phases whose first positive return to the
section again has velocity in the given finite set form a discrete set. -/
theorem discrete : IsDiscrete (launches O L.S V) :=
  analytic_obstruction L h.regular hV unit trans

/-- The same theorem phrased entirely using the time evolution map. -/
theorem discrete_motion : IsDiscrete (observedLaunches O L.S V) := by
  rw [observed_eq O L.S unit]
  exact h.discrete L hV unit trans

/-- A code defined on finite tapes cannot be both injective and
continuous at the blank tape if every step returns in the finite set. -/
theorem impossible {A : Type} [TopologicalSpace A] {a b : A} (hne : b ≠ a)
    (encode : (ℤ → A) → E × E)
    (hc : ContinuousWithinAt encode (finiteTapes a) (fun _ => a))
    (maps : Set.MapsTo encode (finiteTapes a) (launches O L.S V)) :
    ¬ Set.InjOn encode (finiteTapes a) :=
  no_continuous_encoding L h.regular hV unit trans hne encode hc maps

end Billiards.AnalyticObstruction.AnalyticBoundary
