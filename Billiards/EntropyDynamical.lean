module

public import Billiards.Entropy
public import Billiards.EntropySuspended

/-! # Zero entropy of the canonical suspension with the geometric roof -/

@[expose] public section

namespace Billiards.Entropy.BeamChain

open Billiards.Restart Billiards.Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  {Q A : Type} [Fintype Q] [Fintype A] {T : Table Q A} {δ : ℝ} {blank : A} {f : Frame E}
  (S : BeamChain T δ blank f) {O : Oval E}

/-- The suspension here is constructed from the oval itself. There is
no supplied flow or entropy hypothesis. Its time-one map is a continuous
self-map of a compact metric space. -/
theorem canonical_suspension (H : Installed S.sides O) (routing : S.Routing)
    (c : Config Q A) :
    let R := S.suspended H routing
    IsCompact R.band ∧ Continuous R.basePoint ∧ Function.Injective R.basePoint ∧
    (∀ x : closure S.visited,
      R.flow (flightTime O.collision x.val) (R.basePoint x) =
        R.basePoint ⟨O.collision x.val, R.invariant x.property⟩ ∧
      ∀ t : ℝ, 0 < t → t < flightTime O.collision x.val →
        R.flow t (R.basePoint x) ∉ Set.range R.basePoint) ∧
    (∀ z : R.band, ∃ x : closure S.visited, ∃ t ∈ Set.Ico 0 (flightTime O.collision x.val),
      R.flow t (R.basePoint x) = z) ∧
    Dynamics.coverEntropy (R.flow 1) Set.univ = 0 := by
  let R := S.suspended H routing
  have h := routing.mirrors H
  have hc := S.records h.traces h.continuous
  rw [coded_eq H routing] at hc
  have ne : (closure S.visited).Nonempty :=
    ⟨S.ray c 0, subset_closure ⟨c, 0, (weight_pos _).trans_le (S.length_bound c).1, rfl⟩⟩
  exact ⟨R.compact_band, R.base_continuous, R.base_injective, R.first_return,
    R.every_phase, R.flow_entropy ne hc⟩

end Billiards.Entropy.BeamChain
