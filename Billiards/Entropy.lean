module

public import Billiards.EntropyOptics

/-!
# Entropy, §6

For a collision map realizing the specified cap chains we derive the quantitative
bound on every separated family and Mathlib's topological entropy equality.
The metric is the maximum of the distances between positions and velocities.
The theorem concerns the closure of the actual collision set and includes
windows starting arbitrarily far into a single long return.

The hypotheses identify the map and the optical rays, give bounded Lipschitz
side graphs, and assert continuity of the collision map on the coded closure.
The compactness, end-fragment estimates and entropy conclusions are proved
below, rather than being hypotheses of the main theorem.
-/

@[expose] public section

namespace Billiards.Entropy

open Billiards.Coding Billiards.Restart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  {F : E × E → E × E} {Q A : Type} [Fintype Q] [Fintype A]
  {T : Table Q A} {D : ReturnData T F}

theorem CapRealization.record_bound (G : CapRealization D)
    (alphabet : Alphabet A) (label : Q ↪ ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (sides : G.SideBound (height alphabet label ρ))
    (sync : D.Synchronized) (cont : ContinuousOn F (closure D.coded)) :
    CubeBound F (closure D.coded) :=
  D.on_closure cont G.compact G.alternating
    (D.control_of_height alphabet label hρ sync (G.endpoint_bound sides))

/-- Quantitative estimate on all separated families, including at limit
points of the coded collision set. -/
theorem separated_estimate (G : CapRealization D)
    (alphabet : Alphabet A) (label : Q ↪ ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (sides : G.SideBound (height alphabet label ρ)) (sync : D.Synchronized)
    (cont : ContinuousOn F (closure D.coded)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ s : Finset (E × E),
      (↑s : Set (E × E)) ⊆ closure D.coded → Separated F ε n s →
      Real.log (s.card : ℝ) ≤ C * (n : ℝ) ^ (1 / 3 : ℝ) :=
  (G.record_bound alphabet label hρ sides sync cont).separated_log hε

/-- No global continuity or entropy assumption is made on the billiard. -/
theorem collision_entropy (G : CapRealization D)
    (alphabet : Alphabet A) (label : Q ↪ ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (sides : G.SideBound (height alphabet label ρ)) (sync : D.Synchronized)
    (cont : ContinuousOn F (closure D.coded)) (c : Config Q A) :
    Dynamics.coverEntropy F (closure D.coded) = 0 :=
  D.entropy_of_control cont G.compact G.alternating
    (D.control_of_height alphabet label hρ sync (G.endpoint_bound sides)) c

/-- Specialization to the reflection count of the smooth construction.
The witness c ensures that the collision set is nonempty. -/
theorem clock_entropy (a b M : ℕ) (entry : Config Q A → E × E)
    (next : ∀ c : Config Q A,
      F^[clock a b M c.head (T.step c).head] (entry c) = entry (T.step c))
    (G : CapRealization (withClock T F a b M entry next))
    (alphabet : Alphabet A) (label : Q ↪ ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (sides : G.SideBound (height alphabet label ρ))
    (cont : ContinuousOn F (closure (withClock T F a b M entry next).coded))
    (c : Config Q A) :
    Dynamics.coverEntropy F (closure (withClock T F a b M entry next).coded) = 0 :=
  collision_entropy G alphabet label hρ sides
    (ReturnData.withClock_synchronized a b M entry next) cont c

end Billiards.Entropy
