module

public import Billiards.RestartAnalyticPhysical

/-!
# First returns read directly from the billiard motion

The finite-history and motion formulations agree for unit output
velocities. A unit output cannot come from the dummy value of the
totalized motion, and every earlier time is covered by the same history.
-/

@[expose] public section

noncomputable section
namespace Billiards.AnalyticObstruction

open Entropy Billiards.Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {S : Section E} {V : Set E} {p : E × E} {t : ℝ}

theorem actual_of_unit (h : ‖(motion O t p).2‖ = 1) : At O p t (motion O t p) := by
  by_cases a : ∃ q, At O p t q
  · obtain ⟨q,hq⟩ := a
    rwa [hq.value]
  · have e : motion O t p = 0 := by
      unfold motion select
      split
      · contradiction
      · rfl
    simp [e] at h

def observedLaunches (O : Oval E) (S : Section E) (V : Set E) : Set (E × E) :=
  {p | S.onLine p.1 ∧ p.2 ∈ V ∧ ∃ t : ℝ, 0 < t ∧
    S.onLine (motion O t p).1 ∧ (motion O t p).2 ∈ V ∧
    ∀ s : ℝ, 0 < s → s < t → ¬ S.onLine (motion O s p).1}

theorem observed_eq (O : Oval E) (S : Section E) (unit : ∀ v ∈ V, ‖v‖ = 1) :
    observedLaunches O S V = launches O S V := by
  ext p
  constructor
  · rintro ⟨start, hv, t, ht, hit, hw, pre⟩
    refine ⟨start, hv, t, _, ⟨actual_of_unit (unit _ hw), ht, hit, ?_⟩, hw⟩
    intro s hs hlt q hq
    rw [← hq.value]
    exact pre s hs hlt
  · rintro ⟨start, hv, t, q, ⟨a, ht, hit, pre⟩, hw⟩
    refine ⟨start, hv, t, ht, ?_, ?_, fun s hs hlt =>
      pre s hs hlt _ (a.prefix hs.le hlt.le)⟩
    · rwa [a.value]
    · rwa [a.value]

end Billiards.AnalyticObstruction
