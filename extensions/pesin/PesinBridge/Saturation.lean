import PesinBridge.Entire
import PesinBridge.Germ
import PesinBridge.Backwards

/-!
# From a local piece of the graph to saturation of entire leaves

A closed forward-invariant set can contain a leaf neighborhood only on a
null set of centers unless it contains the entire fast leaf through almost
every center. For the graph of a continuous section, the global bijection
then identifies that section as the inverse of the projection.
-/

open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold
open SmoothDynamics.Pesin SmoothDynamics.Frame RenormalisationCLT.Pesin

namespace InvariantGraphs

theorem image_eq_iff_subset_graph {X Y : Type*} {p : Y → X} {φ : X → Y}
    {s : Set X} {t : Set Y} (h : BijOn p t s) (hi : Function.LeftInverse p φ) :
    φ '' s = t ↔ t ⊆ range φ := by
  constructor
  · intro he
    rw [← he]
    exact image_subset_range _ _
  · intro hg
    have hh (y : Y) (hy : y ∈ t) : φ (p y) = y := by
      obtain ⟨x, rfl⟩ := hg hy
      rw [hi x]
    refine Subset.antisymm ?_ fun y hy => ⟨p y, h.mapsTo hy, hh y hy⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := h.surjOn hx
    rwa [hh y hy]

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {ν : Measure X} [IsFiniteMeasure ν] {T : X ≃ X}
  {K : Set X} {t : ℝ}

/-- No choice of a measurable family of disks is needed. -/
theorem ae_leaf_or_no_germ (he : Ergodic T ν) (hi : Continuous T.symm)
    (ht : 0 ≤ t) (hk : IsClosed K) (hK : MapsTo T K K) :
    (∀ᵐ z ∂ν, FastLeaf T t z ⊆ K) ∨ ∀ᵐ z ∂ν, ¬ ContainsTube T t K z := by
  by_cases h : ν {z | ContainsTube T t K z} = 0
  · exact Or.inr (ae_iff.mpr (by simpa only [not_not] using h))
  · exact Or.inl (ae_fastLeaf_subset_of_tube he hi.measurable ht hK
      (fun R => measurableSet_tube_subset hi t R hk) h)

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  {α β : ℝ} {proj : N → M} {φ : M → N}
  {P : ImmersedLeaf I(d) N β} {L : ImmersedLeaf I(k) M α}

/-- In the saturated case the section itself agrees on a neighborhood
with the inverse local diffeomorphism in the two leaf coordinates. -/
theorem DiskProjection.section_inverse (h : DiskProjection proj P L)
    (hid : Function.LeftInverse proj φ) (hs : range P.param ⊆ range φ) :
    ∃ g : E(L.dim) → E(P.dim), LocalDiffeoAtZero β g ∧
      ∀ᶠ v in 𝓝 0, φ (L.param v) = P.param (g v) := by
  obtain ⟨_, ⟨e, rfl, he, h0, hC, hH, hi, hI⟩, hg⟩ := h.lift
  have ht : (0 : E(L.dim)) ∈ e.target := h0 ▸ e.map_source he
  have hz : e.symm 0 = 0 := by rw [← h0, e.left_inv he]
  refine ⟨e.symm, ⟨e.symm, rfl, ht, hz, hi, hI, hC, hH⟩, ?_⟩
  have lim : Tendsto e.symm (𝓝 0) (𝓝 0) := hz ▸ hi.continuousAt.tendsto
  filter_upwards [e.open_target.mem_nhds ht, lim.eventually hg] with v hv hgv
  rw [e.right_inv hv] at hgv
  obtain ⟨y, hy⟩ := hs (mem_range_self (e.symm v))
  rw [hgv, ← hy, hid y]

variable [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [ConnectedSpace N]
  [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]
  {a : ℝ}

set_option maxHeartbeats 1500000 in
/-- For a continuous invariant section, containment of a neighborhood
of the lifted center in the graph is, almost surely, equivalent to
saturation of both entire leaves. In that case the section is locally
the inverse projection in the two leaf coordinates at the center. -/
theorem graph_germ_criterion (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) (hp : ContMDiff I(d) I(k) ∞ proj)
    (hs : ∀ z, Function.Surjective (mfderiv I(d) I(k) proj z)) (hd : k < d)
    (hfac : Function.Semiconj proj F f) (hm : Continuous φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hap : 0 < a) (ha : ∀ᵐ x ∂μ, a ∈ exponentsAt I(k) f x)
    (hvert : ∀ᵐ x ∂μ, ∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x), b < a) :
    ∃ (τ : ℝ) (du : ℕ), 0 < τ ∧ τ < a ∧ 0 < du ∧ ∀ᵐ x ∂μ,
      (∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x), b < τ) ∧
      IsLeast (exponentsAt I(k) f x ∩ Ici τ) a ∧
      IsLeast (exponentsAt I(d) F (φ x) ∩ Ici τ) a ∧
      ∃ (L : ImmersedLeaf I(k) M α) (P : ImmersedLeaf I(d) N β),
        L.dim = du ∧ P.dim = du ∧ FastDisk I(k) f.toHomeomorph.toEquiv τ x L ∧
        FastDisk I(d) F.toHomeomorph.toEquiv τ (φ x) P ∧ DiskProjection proj P L ∧
        BijOn proj (range P.param) (range L.param) ∧
        ((∀ᶠ u in 𝓝 0, P.param u ∈ range φ) ↔ φ '' range L.param = range P.param) ∧
        (φ '' range L.param = range P.param →
          ∃ g : E(L.dim) → E(P.dim), LocalDiffeoAtZero β g ∧
            ∀ᶠ v in 𝓝 0, φ (L.param v) = P.param (g v)) := by
  obtain ⟨σ, τ, du, hσ, hστ, hτa, hdu, hpair⟩ :=
    bijective_fast_projection f F μ he hp hs hd hfac hm.measurable hφ hid hap ha hvert
  have hmp : MeasurePreserving φ μ (μ.map φ) := ⟨hm.measurable, rfl⟩
  have : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  let T := F.toHomeomorph.toEquiv
  have he' : Ergodic T (μ.map φ) :=
    hmp.ergodic_of_ergodic_semiconj he F.toHomeomorph.continuous.measurable hφ
  have hk : IsClosed (range φ) := (isCompact_range hm).isClosed
  have hK : MapsTo T (range φ) (range φ) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, hφ x⟩
  have hfull : ∀ᵐ z ∂μ.map φ, ContainsTube T τ (range φ) z → FastLeaf T τ z ⊆ range φ := by
    rcases ae_leaf_or_no_germ he' F.toHomeomorph.symm.continuous (hσ.trans hστ).le hk hK with h | h
    · exact h.mono fun _ hz _ => hz
    · exact h.mono fun _ hz h' => (hz h').elim
  refine ⟨τ, du, hσ.trans hστ, hτa, hdu, ?_⟩
  filter_upwards [hpair, ae_of_ae_map hm.measurable.aemeasurable hfull] with x hx h
  obtain ⟨hvert', hb, hf, L, P, hl, hu, hL, hP, hproj, hbij, _⟩ := hx
  have heq := image_eq_iff_subset_graph hbij hid
  have hcut (s : Set ℝ) (hs : IsLeast (s ∩ Ioi σ) a) : IsLeast (s ∩ Ici τ) a :=
    ⟨⟨hs.1.1, hτa.le⟩, fun _ hy => hs.2 ⟨hy.1, hστ.trans_le hy.2⟩⟩
  refine ⟨fun b hb => (hvert' b hb).trans hστ, hcut _ hb, hcut _ hf, L, P, hl, hu,
    hL, hP, hproj, hbij, ?_, fun h' => hproj.section_inverse hid (heq.mp h')⟩
  rw [heq, ← hP.containsTube_iff]
  constructor
  · intro hg
    rw [← hP.leaf]
    exact h hg
  · intro hh
    exact (hP.containsTube_iff _).mpr (.of_forall fun u => hh (mem_range_self u))

end InvariantGraphs
