module

public import Billiards.EntropyDynamical
public import Billiards.EntropyProjection
public import Billiards.EntropyHits

/-!
# Continuous time on the closure of physical collision histories

Every point of the suspension is an elapsed time over the closure of
the actual hits. The time-one entropy is zero, the position varies
continuously, and the position together with the outgoing velocity
uniquely determines the suspended point.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Optics Billiards.Restart Billiards.Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def SuspensionData (O : Oval E) (K : Set (E × E)) : Prop :=
  ∃ R : FlightBase O.collision K,
    R.roof = flightTime O.collision ∧ IsCompact R.band ∧
    Continuous R.basePoint ∧ Function.Injective R.basePoint ∧
    (∀ x : K, R.observe (R.basePoint x) = x.val) ∧
    (∀ x : K,
      R.flow (R.roof x.val) (R.basePoint x) =
        R.basePoint ⟨O.collision x.val, R.invariant x.property⟩ ∧
      ∀ t : ℝ, 0 < t → t < R.roof x.val →
        R.flow t (R.basePoint x) ∉ Set.range R.basePoint) ∧
    (∀ z : R.band, ∃ x : K, ∃ t ∈ Set.Ico 0 (R.roof x.val),
      R.flow t (R.basePoint x) = z) ∧
    Function.Injective R.observe ∧ Continuous (fun z : R.band => (R.observe z).1) ∧
    (∀ z : R.band, ∀ t : ℝ, 0 ≤ t → At O (R.observe z) t (R.observe (R.flow t z))) ∧
    Dynamics.coverEntropy (R.flow 1) Set.univ = 0

theorem BeamChain.suspended_hits [ProperSpace E] {Q A : Type} [Finite Q] [Finite A]
    {T : Table Q A} {δ : ℝ} {blank : A} {f : Frame E}
    (S : BeamChain T δ blank f) {O : Oval E} (H : Installed S.sides O)
    (routing : S.Routing) (c : Config Q A) : SuspensionData O (closure (S.hits O)) := by
  let _ := Fintype.ofFinite Q
  let _ := Fintype.ofFinite A
  rw [S.hits_eq H routing]
  let R := S.suspended H routing
  have ph : R.Physical := S.physical H routing
  obtain ⟨hc,hb,hi,hf,he,hz⟩ := S.canonical_suspension H routing c
  exact ⟨R, rfl, hc, hb, hi, R.observe_base, hf, he,
    R.observe_injective ph, R.position_continuous ph, R.follows ph, hz⟩

end Billiards.Entropy
