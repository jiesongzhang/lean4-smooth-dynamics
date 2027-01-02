module

public import Billiards.EntropyOrbit

/-! # Two-sided invariance

The coding uses every configuration, so each block has a predecessor even
at the point where the head moves. The complete image of the closure is
the same set once compactness and continuity on the closure are known.
-/

@[expose] public section

namespace Billiards.Entropy.ReturnData

open Billiards.Restart

variable {Q A : Type} {T : Table Q A}
  {X : Type*} {F : X → X} (D : ReturnData T F)

theorem onto : Set.SurjOn F D.coded D.coded := by
  rintro x ⟨c, i, hi, rfl⟩
  cases i with
  | zero =>
    let d := T.previous c
    have h := D.positive d
    refine ⟨F^[D.duration d - 1] (D.entry d), ⟨d, _, by omega, rfl⟩, ?_⟩
    rw [← Function.iterate_succ_apply' F, show (D.duration d - 1).succ = D.duration d by omega, D.next]
    simp [d]
  | succ i =>
    exact ⟨F^[i] (D.entry c), ⟨c, i, by omega, rfl⟩,
      (Function.iterate_succ_apply' F i (D.entry c)).symm⟩

theorem invariant_both [MetricSpace X] (hc : IsCompact (closure D.coded))
    (hf : ContinuousOn F (closure D.coded)) :
    F '' closure D.coded = closure D.coded := by
  apply Set.Subset.antisymm (D.invariant.closure_of_continuousOn hf).image_subset
  apply closure_minimal _ (hc.image_of_continuousOn hf).isClosed
  intro x hx
  obtain ⟨y, hy, eq⟩ := D.onto hx
  exact ⟨y, subset_closure hy, eq⟩

end Billiards.Entropy.ReturnData
