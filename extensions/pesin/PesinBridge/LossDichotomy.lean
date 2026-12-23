import PesinBridge.GraphLoss
import PesinBridge.GraphSubordinate
import PesinBridge.SaturationLaws
import PesinBridge.PositiveStep

/-!
# Entropy loss and saturation of entire fast leaves

The hypotheses on the partition concern only the base. On the graph we
construct a subordinate increasing generator and prove the equality case
as well as the almost-sure failure of saturation under positive loss.
-/

open Filter Topology MeasureTheory MeasurableSpace Set Bundle Manifold
open scoped NNReal ContDiff Manifold
open SmoothDynamics.ConditionalPlaques RenormalisationCLT.Pesin

namespace InvariantGraphs

/-- The outstanding base conditions at a fixed spectral cut. Neither
generation nor any property of a conditional law upstairs is assumed. -/
structure BasePartition {M Y : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure M) [IsProbabilityMeasure μ] (f : M ≃ M) (t : ℝ) (a : M → Y) : Prop where
  meas : Measurable a
  increasing : mY.comap a ≤ (mY.comap a).comap f
  leaf : ∀ᵐ x ∂μ, ∀ y, a y = a x → y ∈ FastLeaf f t x
  inner : ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ Tube f t r x ⊆ {y | a y = a x}
  bounded : BddAbove (finiteRates μ f a)
  support : ∀ᵐ x ∂μ, TubeSupport f t x (law μ a x)

/-- A graph label with the entropy and saturation conclusions at the
chosen cut. The conditional measures are for the two original spaces. -/
structure LossDichotomy {M N Y B : Type} [MetricSpace M] [MetricSpace N]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace B] [StandardBorelSpace B]
    (μ : Measure M) [IsProbabilityMeasure μ] (ν : Measure N) [IsProbabilityMeasure ν]
    (f : M ≃ M) (F : N ≃ N) (proj : N → M) (φ : M → N)
    (t : ℝ) (a : M → Y) (c : N → B) : Prop where
  subordinate : SubordinateMod ν F t c
  comparison : GraphComparison μ ν f F proj φ t a c
  zero : labelLoss μ ν f F a c = 0 ↔
    ∀ᵐ x ∂μ, φ '' FastLeaf f t x = FastLeaf F t (φ x)
  positive : 0 < labelLoss μ ν f F a c ↔
    ∀ᵐ x ∂μ, φ '' FastLeaf f t x ≠ FastLeaf F t (φ x)

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k du : ℕ} {N M Y : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [MeasurableSpace Y] [StandardBorelSpace Y]
  {α β t : ℝ} {proj : N → M} {φ : M → N} {K : ℝ≥0}
  {μ : Measure M} [IsProbabilityMeasure μ] [IsProbabilityMeasure (μ.map φ)]
  {f : M ≃ M} {F : N ≃ N} {a : M → Y}

/-- Construct the graph partition and derive both sides of the
dichotomy from the given base data and the geometric projection theorem. -/
theorem BasePartition.loss_dichotomy (p : BasePartition μ f t a)
    (he : Ergodic f μ) (hi : Measurable f.symm)
    (hF : Measurable F) (hFi : Continuous F.symm) (hp : LipschitzWith K proj)
    (hc : Continuous φ) (hid : Function.LeftInverse proj φ)
    (hfac : Function.Semiconj proj F f) (hφ : Function.Semiconj φ f F) (ht : 0 < t)
    (hg : ∀ᵐ x ∂μ, FastPairAt d k α β f F proj φ t du x) :
    ∃ (B : Type) (_ : MeasurableSpace B) (_ : StandardBorelSpace B) (c : N → B),
      LossDichotomy μ (μ.map φ) f F proj φ t a c := by
  obtain ⟨B, mB, hB, b, Z, hb, href, hinc, hZ, hcode⟩ :=
    exists_increasing_lift_label hp.continuous hc.measurable hFi hi he.toMeasurePreserving
      hφ (hg.mono fun _ hx => hx.bijective) p.meas p.leaf p.increasing
  have hr : FastRefinement μ f F t φ a b := ⟨hb, href, hinc, Z, hZ, hcode⟩
  have hg' : ∀ᵐ x ∂μ, ∃ P : ImmersedLeaf I(d) N β, FastDisk I(d) F t (φ x) P := by
    filter_upwards [hg] with x hx
    obtain ⟨_, P, _, _, _, hP, _⟩ := hx
    exact ⟨P, hP⟩
  have comp := hr.comparison he.toMeasurePreserving hi hF hp.continuous.measurable
    hc.measurable hid hfac hφ ht p.meas p.increasing p.leaf p.bounded
  have heq := comp.conditional.trans
    (conditional_fast_iff_saturation hc hid hg p.meas p.leaf p.support)
  refine ⟨B, mB, hB, b ∘ proj, hr.graph_subordinate hp hc hid hfac p.inner hg', comp, heq, ?_⟩
  constructor
  · intro h
    exact ae_not_saturated he hFi hc hF hφ hid ht hg (fun he' => h.ne' (heq.mpr he'))
  · intro h
    refine comp.nonneg.lt_of_ne fun e => ?_
    obtain ⟨_, hn, hy⟩ := (h.and (heq.mp e.symm)).exists
    exact hn hy

end InvariantGraphs
