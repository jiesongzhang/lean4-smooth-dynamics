import TheoremBBridge.AmbientRelativeEnvelope

/-!
# Reading two extra words on the base

Extend each symbol by the target symbol in its own direction. An
extension match still gives the old word test. Projection of a
nearby witness puts the two additional words in the common support.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting

local notation "V(" m ")" => EuclideanSpace ℝ (Fin m)

variable {Y X : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {F : Y ≃ Y} {T : X ≃ X} {π : Y → X} {C χ ψ d e a b u v : ℝ}
    {L J K : ℝ≥0} {S : Set Y} {E : Set X} {m : ℕ}
    {p q : Block X} {P Q : Block Y} {f : Y → V(m)}


def RelativeTest (π : Y → X) (F : Y ≃ Y) (S : Set Y) (P Q : Block Y)
    (f : Y → V(m)) (χ C : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ x ∈ S, ∀ z ∈ S,
    Match S (scale (-χ) n) (Names F P.read n) x z →
    Match S (scale (-χ) n) (Names F.symm Q.read n) x z →
    dist (f z) (f x) < 2 * scale (-χ) n → dist (π z) (π x) < 2 * scale (-χ) n →
    dist z x < C * scale (-χ) n

def extended (hπ : Measurable π) (P : Block Y) (p : Block X) : Block Y :=
  P.pair ⟨p.I,inferInstance,inferInstance,inferInstance,p.read ∘ π,p.meas.comp hπ⟩

omit [CompactSpace X] [BorelSpace X] [CompactSpace Y] [BorelSpace Y] in
theorem projected_seen {hπ : Measurable π} {hF : Measurable F} {ht : Measurable T}
    (hs : Function.Semiconj π F T) (hl : LipschitzWith K π) (hS : MapsTo π S E)
    {x : X} {z y : Y} {n : ℕ} {r t : ℝ}
    (h : y ∈ seen S (centeredWord hF (extended hπ P p).meas n) t z)
    (hx : dist x (π z) < r/4) (hr : K * t ≤ r/4) :
    π y ∈ seen E (centeredWord ht p.meas n) (r/2) x := by
  obtain ⟨v,hv,hv',he⟩ := h
  refine ⟨π v,hS hv,?_,?_⟩
  · linarith only [dist_triangle_right (π v) x (π z), hl.dist_le_mul_of_le hv'.le, hx,hr]
  funext j
  change p.read (T^[j.val] (π y)) = p.read (T^[j.val] (π v))
  rw [←hs.iterate_right _ y,←hs.iterate_right _ v]
  exact congrArg Prod.snd (congrFun he j)

omit [CompactSpace X] [BorelSpace X] [CompactSpace Y] [BorelSpace Y] [MetricSpace X] in
theorem extended_match {hπ : Measurable π} {hF : Measurable F} {x z y : Y} {n : ℕ}
    {r t : ℝ} (hr : t ≤ r)
    (hx : y ∈ seen S (centeredWord hF (extended hπ P p).meas n) t x)
    (hz : y ∈ seen S (centeredWord hF (extended hπ P p).meas n) t z) :
    Match S r (Names F P.read n) x z := by
  obtain ⟨u,hu,hu',v,hv,hv',he⟩ := match_seen hx hz
  exact ⟨u,hu,hu'.trans_le hr,v,hv,hv'.trans_le hr,fun j hj =>
    congrArg Prod.fst (congrFun he ⟨j,Nat.lt_succ_of_le hj⟩)⟩

end InvariantGraphs.TwoSided.Counting
