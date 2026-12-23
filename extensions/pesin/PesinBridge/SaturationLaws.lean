import PesinBridge.SupportGerm
import PesinBridge.LiftEntropy

/-!
# The saturation dichotomy for a conditional lift

Only the base law needs full local support. For a continuous section the
conditional fast relation is equivalent to equality on entire leaves.
A failure of this relation excludes saturation at almost every center.
-/

open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold
open SmoothDynamics.ConditionalPlaques SmoothDynamics.Pesin RenormalisationCLT.Pesin

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
    [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {α β t : ℝ} {proj : N → M} {φ : M → N}
  {μ : Measure M} [IsProbabilityMeasure μ] {f : M ≃ M} {F : N ≃ N}

/-- The geometric data at a typical pair of centers. The choice of charts
is pointwise and does not have to be measurable. -/
def FastPairAt (d k : ℕ) {N M : Type}
    [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
    [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
    (α β : ℝ) (f : M ≃ M) (F : N ≃ N) (proj : N → M) (φ : M → N)
    (t : ℝ) (du : ℕ) (x : M) : Prop :=
  ∃ (L : ImmersedLeaf I(k) M α) (P : ImmersedLeaf I(d) N β),
    L.dim = du ∧ P.dim = du ∧ FastDisk I(k) f t x L ∧ FastDisk I(d) F t (φ x) P ∧
    DiskProjection proj P L ∧ BijOn proj (range P.param) (range L.param) ∧
    ((∀ᶠ u in 𝓝 0, P.param u ∈ range φ) ↔ φ '' range L.param = range P.param) ∧
    (φ '' range L.param = range P.param →
      ∃ g : E(L.dim) → E(P.dim), LocalDiffeoAtZero β g ∧
        ∀ᶠ v in 𝓝 0, φ (L.param v) = P.param (g v))

variable {du : ℕ} {x : M}

omit [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
theorem FastPairAt.bijective (h : FastPairAt d k α β f F proj φ t du x) :
    BijOn proj (FastLeaf F t (φ x)) (FastLeaf f t x) := by
  obtain ⟨_, _, _, _, hL, hP, _, hb, _⟩ := h
  rwa [hL.leaf, hP.leaf]


omit [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [BorelSpace M] in
theorem FastPairAt.saturated {ρ : Measure M} (h : FastPairAt d k α β f F proj φ t du x)
    (hid : Function.LeftInverse proj φ) (hc : Continuous φ)
    (hs : TubeSupport f t x ρ) (hae : ∀ᵐ y ∂ρ, φ y ∈ FastLeaf F t (φ x)) :
    φ '' FastLeaf f t x = FastLeaf F t (φ x) := by
  obtain ⟨_, _, _, _, hL, hP, hπ, hb, hi, _⟩ := h
  rw [hL.leaf, hP.leaf]
  exact hi.mp (hπ.graph_germ_of_tube_support hP hL hb hid hc hs hae)

variable {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] {a : M → Y}

omit [MeasurableSpace N] [BorelSpace N] [CompactSpace N] in
theorem conditional_fast_iff_saturation (hc : Continuous φ) (hid : Function.LeftInverse proj φ)
    (hg : ∀ᵐ x ∂μ, FastPairAt d k α β f F proj φ t du x)
    (ha : Measurable a) (hsub : ∀ᵐ x ∂μ, ∀ y, a y = a x → y ∈ FastLeaf f t x)
    (hs : ∀ᵐ x ∂μ, TubeSupport f t x (law μ a x)) :
    (∀ᵐ x ∂μ, ∀ᵐ y ∂law μ a x, φ y ∈ FastLeaf F t (φ x)) ↔
      ∀ᵐ x ∂μ, φ '' FastLeaf f t x = FastLeaf F t (φ x) := by
  constructor
  · intro h
    filter_upwards [h, hg, hs] with x hx hpair hsup using hpair.saturated hid hc hsup hx
  · intro h
    filter_upwards [h, hsub, ae_same_label (μ := μ) ha] with x hx hs' hy
    filter_upwards [hy] with y he
    rw [← hx]
    exact mem_image_of_mem _ (hs' y he)

/-- Ergodicity upgrades the negation of almost-everywhere saturation
to almost-everywhere failure, even though no leaf charts were selected. -/
theorem ae_not_saturated (he : Ergodic f μ) (hi : Continuous F.symm) (hc : Continuous φ)
    (hF : Measurable F) (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (ht : 0 < t) (hg : ∀ᵐ x ∂μ, FastPairAt d k α β f F proj φ t du x)
    (h : ¬ ∀ᵐ x ∂μ, φ '' FastLeaf f t x = FastLeaf F t (φ x)) :
    ∀ᵐ x ∂μ, φ '' FastLeaf f t x ≠ FastLeaf F t (φ x) := by
  have hmp : MeasurePreserving φ μ (μ.map φ) := ⟨hc.measurable, rfl⟩
  have : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr inferInstance
  have he' : Ergodic F (μ.map φ) := hmp.ergodic_of_ergodic_semiconj he hF hφ
  have hK : MapsTo F (range φ) (range φ) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, hφ x⟩
  rcases ae_leaf_or_no_germ he' hi ht.le (isCompact_range hc).isClosed hK with hs | hn
  · apply (h _).elim
    filter_upwards [hg, ae_of_ae_map hc.measurable.aemeasurable hs] with x hpair hx
    exact (image_eq_iff_subset_graph hpair.bijective hid).mpr hx
  · filter_upwards [hg, ae_of_ae_map hc.measurable.aemeasurable hn] with x hpair hx
    obtain ⟨_, _, _, _, hL, hP, _, _, hiff, _⟩ := hpair
    rw [hL.leaf, hP.leaf]
    exact fun heq => hx ((hP.containsTube_iff _).mpr (hiff.mpr heq))

end InvariantGraphs
