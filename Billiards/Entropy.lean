module

public import Billiards.EntropyOptics
public import Billiards.EntropyDiscrete
public import Billiards.EntropyPlane
public import Billiards.EntropyEnumeration
public import Billiards.EntropyMatching
public import Billiards.EntropyFlow
public import Billiards.EntropyEuclidean
public import Billiards.EntropyBeams
public import Billiards.EntropyInvariance
public import Billiards.EntropyScale
public import Billiards.EntropySuspension

/-!
# Entropy, §6

For a collision map realizing the specified cap chains we derive the quantitative
bound on every separated family and Mathlib's topological entropy equality.
The quantitative conclusion uses the Euclidean product distance of the paper.
The theorem concerns the closure of the actual collision set and includes
windows starting arbitrarily far into a single long return.

The abstract counting argument first isolates continuity on the coded
closure and the optical estimates. The oval theorems at the end then
derive these inputs from containment of the four arcs and the served
beam equations. For the suspension we prove a finite-cover estimate
directly, using time bins at sparsely sampled collision indices.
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

/-- The time-one map on the region swept out between all collision phases.
The flight times and the suspended chart need only be continuous over the
coded closure. -/
theorem suspension_entropy {Y : Type*} [MetricSpace Y] {g : Y → Y}
    (G : CapRealization D) (alphabet : Alphabet A) (label : Q ↪ ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) (sides : G.SideBound (height alphabet label ρ))
    (sync : D.Synchronized) (cont : ContinuousOn F (closure D.coded))
    (c : Config Q A) (R : RoofData F (closure D.coded) g) :
    Dynamics.coverEntropy g R.region = 0 :=
  R.zero_entropy G.compact ⟨D.entry c, subset_closure (D.entry_mem c)⟩
    (G.record_bound alphabet label hρ sides sync cont)

namespace BeamChain

open Billiards.Optics

variable {f : Frame E} {blank : A} {δ : ℝ}
  (S : BeamChain T δ blank f) (hF : S.Traces F)

theorem records (cont : ContinuousOn F (closure (S.data hF).coded)) :
    CubeBound F (closure (S.data hF).coded) :=
  (S.realization hF).record_bound S.P.alphabet S.P.label S.P.pos (S.side_bound hF)
    (S.synchronized hF) cont

/-- The compact collision set, its invariance, the quantitative estimate
in the paper's metric, and zero topological entropy per collision. -/
theorem entropy (cont : ContinuousOn F (closure (S.data hF).coded)) (c : Config Q A) :
    let K := closure (S.data hF).coded
    IsCompact K ∧ F '' K = K ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      Real.log (sepNumber F K ε n : ℝ) ≤ C * (n : ℝ) ^ (1 / 3 : ℝ)) ∧
    Dynamics.coverEntropy F K = 0 := by
  have hc := (S.realization hF).compact
  have bound := S.records hF cont
  refine ⟨hc, (S.data hF).invariant_both hc cont, fun _ hε => bound.euclidean_log hε, ?_⟩
  exact bound.zero_entropy ⟨_, subset_closure ((S.data hF).entry_mem c)⟩
    ((S.data hF).invariant.closure_of_continuousOn cont)

theorem flow_entropy {Y : Type*} [MetricSpace Y] {g : Y → Y}
    (cont : ContinuousOn F (closure (S.data hF).coded)) (c : Config Q A)
    (R : RoofData F (closure (S.data hF).coded) g) :
    Dynamics.coverEntropy g R.region = 0 :=
  R.zero_entropy (S.realization hF).compact ⟨_, subset_closure ((S.data hF).entry_mem c)⟩
    (S.records hF cont)

/-- The actual continuous flow with the geometric flight time as roof.
Compactness, two-sided invariance and zero entropy follow from the local
ray equations, continuity on the closure, and the collision section. -/
theorem continuous_time {Y : Type*} [MetricSpace Y] {φ : Flow ℝ Y}
    {s : E × E → Y} (cont : ContinuousOn F (closure (S.data hF).coded))
    (sectionLaw : FlowSection φ s F (closure (S.data hF).coded)) (c : Config Q A) :
    let Ω := swept φ s F (closure (S.data hF).coded)
    IsCompact Ω ∧ IsInvariant φ Ω ∧ Dynamics.coverEntropy (φ 1) Ω = 0 := by
  have hc := (S.realization hF).compact
  exact sectionLaw.suspension cont hc ((S.data hF).invariant_both hc cont)
    (S.flight_bounds hF cont) ⟨_, subset_closure ((S.data hF).entry_mem c)⟩ (S.records hF cont)

/-- The entropy theorem for an actual oval. Its geometric hypotheses
are containment of the four arcs and the local optical beam equations. -/
theorem oval_entropy {O : Oval E} (H : Installed S.sides O) (routing : S.Routing)
    (c : Config Q A) :
    let K := closure S.visited
    IsCompact K ∧ O.collision '' K = K ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      Real.log (sepNumber O.collision K ε n : ℝ) ≤ C * (n : ℝ) ^ (1 / 3 : ℝ)) ∧
    Dynamics.coverEntropy O.collision K = 0 := by
  have he := S.entropy (routing.mirrors H).traces (routing.mirrors H).continuous c
  rwa [coded_eq H routing] at he

omit [Fintype Q] [Fintype A] in
theorem regular_set {O : Oval E} (H : Installed S.sides O) (routing : S.Routing)
    (c : Config Q A) :
    let K := closure S.visited
    ContinuousOn O.collision K ∧
    (∀ z ∈ K, (1:ℝ)/2 ≤ flightTime O.collision z ∧ flightTime O.collision z ≤ 4) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ K, inner ℝ z.2 (O.normal z.1) ≤ -η := by
  have h := routing.mirrors H
  have sub := h.subset_phases
  have hc := h.continuous
  have hb := S.flight_bounds h.traces hc
  rw [coded_eq H routing] at sub hc hb
  have hm : S.ray c 0 ∈ closure S.visited :=
    subset_closure ⟨c, 0, (weight_pos _).trans_le (S.length_bound c).1, rfl⟩
  obtain ⟨η, hη, low⟩ := O.uniform_transverse ⟨_, sub hm⟩
  exact ⟨hc, hb, η, hη, fun z hz => low z (sub hz)⟩

/-- The flow need only agree at successive collisions, which occur after
the time given by the unit-speed chord. -/
theorem oval_flow_entropy {O : Oval E} (H : Installed S.sides O) (routing : S.Routing)
    {Y : Type*} [MetricSpace Y] {φ : Flow ℝ Y} {s : E × E → Y}
    (sectionLaw : FlowSection φ s O.collision (closure S.visited)) (c : Config Q A) :
    let Ω := swept φ s O.collision (closure S.visited)
    IsCompact Ω ∧ IsInvariant φ Ω ∧ Dynamics.coverEntropy (φ 1) Ω = 0 := by
  rw [← coded_eq H routing] at sectionLaw ⊢
  exact S.continuous_time (routing.mirrors H).traces (routing.mirrors H).continuous sectionLaw c

end BeamChain
end Billiards.Entropy
