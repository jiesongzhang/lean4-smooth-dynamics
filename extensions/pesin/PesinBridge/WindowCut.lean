import PesinBridge.FastAtoms
import PesinBridge.FastPartition
import PesinBridge.EntropyGap
import PesinBridge.TubeLeaf
import PesinBridge.SmoothFactor

/-!
# Moving the contraction rate inside the spectral gap

Raising the cut preserves the entropy on every increasing subordinate
partition. We can therefore choose a fresh partition with a faster outer
tube estimate and still test the loss at the original cut.
-/

open Filter MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold
open SmoothDynamics.Pesin RenormalisationCLT.Pesin

namespace InvariantGraphs

section

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X ≃ X} {τ t r : ℝ}

/-- Raising the cut in a region of constant leaves preserves the entire
characterization of entropy by increasing subordinate labels. -/
theorem HasFastEntropy.raise_cut (hr : HasFastEntropy μ f τ r)
    (hf : MeasurePreserving f μ μ) (hi : Continuous f.symm) (ht : 0 < t) (hτt : τ ≤ t)
    (hleaf : ∀ᵐ x ∂μ, FastLeaf f τ x = FastLeaf f t x) : HasFastEntropy μ f t r := by
  obtain ⟨Y, mY, hY, a, ha⟩ := hr.exists_label
  have ha' : IncreasingSubordinate μ f t a :=
    ⟨ha.meas, ha.increasing, ha.sub.raise_cut hτt hleaf⟩
  have h := hr.all_labels ha
  have hfin := ((upperBound_finiteRates_iff hf.measurable ha.meas).mp h.1).1
  rw [h.unique (hfin.isLUB hf.measurable ha.meas)]
  exact ha'.entropy hf hi ht hfin

end

/-- Only equality of the lifted fast leaves at typical centers is needed
to read the same refinement at another threshold. -/
theorem FastRefinement.of_leaf_eq {M N Y B : Type} [MeasurableSpace M] [MetricSpace N]
    [MeasurableSpace Y] [MeasurableSpace B] {μ : Measure M}
    {f : M ≃ M} {F : N ≃ N} {φ : M → N} {a : M → Y} {b : M → B} {τ t : ℝ}
    (h : FastRefinement μ f F t φ a b)
    (hleaf : ∀ᵐ x ∂μ, FastLeaf F τ (φ x) = FastLeaf F t (φ x)) :
    FastRefinement μ f F τ φ a b := by
  obtain ⟨Z, hz, hZ⟩ := h.atoms
  refine ⟨h.meas, h.refines, h.increasing,
    Z ∩ {x | FastLeaf F τ (φ x) = FastLeaf F t (φ x)}, hz.and hleaf, ?_⟩
  intro x hx y hy
  rw [show FastLeaf F τ (φ x) = FastLeaf F t (φ x) from hx.2]
  exact hZ x hx.1 y hy.1

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  {α β : ℝ} {proj : N → M} {φ : M → N}
  [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [ConnectedSpace N]
  [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]
  {a τ t hbase hgraph : ℝ}

set_option maxHeartbeats 2400000 in
/-- Choose faster cylinders for a window estimate while retaining the
given entropy loss and the refinement at the original threshold. -/
theorem exists_window_cut (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure (μ.map φ)]
    (he : Ergodic f μ) (hp : ContMDiff I(d) I(k) ∞ proj)
    (hfac : Function.Semiconj proj F f) (hm : Continuous φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hτ : 0 < τ) (hτt : τ < t) (hta : t < a)
    (hf : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(k) f x ∩ Ici τ) a)
    (hF : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(d) F (φ x) ∩ Ici τ) a)
    (hbij : ∀ᵐ x ∂μ, BijOn proj (FastLeaf F.toHomeomorph.toEquiv τ (φ x))
      (FastLeaf f.toHomeomorph.toEquiv τ x))
    (hb : HasFastEntropy μ f.toHomeomorph.toEquiv τ hbase)
    (hg : HasFastEntropy (μ.map φ) F.toHomeomorph.toEquiv τ hgraph) :
    ∃ (P : MeasurablePartition M) (B : Type) (_ : MeasurableSpace B)
      (_ : StandardBorelSpace B) (b : M → B),
      FastAtoms μ f.toHomeomorph.toEquiv t P ∧
      NameGenerates μ f.toHomeomorph.toEquiv P.index ∧
      FiniteStep μ f.toHomeomorph.toEquiv P.index ∧
      FastRefinement μ f.toHomeomorph.toEquiv F.toHomeomorph.toEquiv τ φ P.index b ∧
      stepRate μ f.toHomeomorph.toEquiv P.index - stepRate μ f.toHomeomorph.toEquiv b =
        hbase - hgraph := by
  let g := f.toHomeomorph.toEquiv
  let G := F.toHomeomorph.toEquiv
  have hmp : MeasurePreserving φ μ (μ.map φ) := ⟨hm.measurable, rfl⟩
  have he' : Ergodic G (μ.map φ) :=
    hmp.ergodic_of_ergodic_semiconj he F.toHomeomorph.continuous.measurable hφ
  have hemb := hm.measurable.measurableEmbedding hid.injective
  obtain ⟨σ, hσ, hgap⟩ := exists_gap_below_cut f μ he hτ (hτt.trans hta) hf
  obtain ⟨ρ, hρ, hgap'⟩ := exists_gap_below_cut F (μ.map φ) he' hτ (hτt.trans hta)
    (hemb.ae_map_iff.mpr hF)
  have ht := hτ.trans hτt
  have hl := fastLeaf_gap_eq f μ he hτ hσ hτt.le hta hgap
  have hL := fastLeaf_gap_eq F (μ.map φ) he' hτ hρ hτt.le hta hgap'
  have hL' := hemb.ae_map_iff.mp hL
  have hb' := hb.raise_cut he.toMeasurePreserving f.toHomeomorph.symm.continuous ht hτt.le hl
  have hg' := hg.raise_cut he'.toMeasurePreserving F.toHomeomorph.symm.continuous ht hτt.le hL
  obtain ⟨_, _, hgeo⟩ := fastLeaf_gap_control f μ he ht (hσ.trans hτt) hta hgap
  obtain ⟨_, _, hgeo'⟩ := fastLeaf_gap_control F (μ.map φ) he' ht (hρ.trans hτt) hta hgap'
  have hbaseDisk : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, FastDisk I(k) g t x L := by
    filter_upwards [hgeo] with x hx
    obtain ⟨L, _, hL⟩ := hx
    exact ⟨L, hL⟩
  have hgraphDisk : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(d) N β, FastDisk I(d) G t (φ x) L := by
    filter_upwards [hemb.ae_map_iff.mp hgeo'] with x hx
    obtain ⟨L, _, hL⟩ := hx
    exact ⟨L, hL⟩
  have hbij' : ∀ᵐ x ∂μ, BijOn proj (FastLeaf G t (φ x)) (FastLeaf g t x) := by
    filter_upwards [hbij, hl, hL'] with x hx hy hz
    rwa [hy, hz] at hx
  have hcut : ∀ᵐ x ∂μ, ∀ R : ℝ, Tube g t R x ⊆ FastLeaf g t x := by
    filter_upwards [hl] with x hx R y hy
    rw [← hx]
    have hd : dist x y ≤ R := by simpa using hy 0
    exact ⟨t, hτt, R, dist_nonneg.trans hd, .of_forall hy⟩
  have hi : Continuous g.symm := f.toHomeomorph.symm.continuous
  obtain ⟨P, hinc, hin, hout, hblock⟩ :=
    exists_fast_partition he f.toHomeomorph.continuous hi ht hbaseDisk
  have p : FastAtoms μ g t P := ⟨hinc, hin, hout, hblock⟩
  have hgen := nameGenerates_of_fast (f := g) he.toMeasurePreserving hi.measurable
    P.measurable_index hinc ht (p.leaf hcut)
  have hr := hb'.all_labels (p.subordinate hcut)
  have hfin := ((upperBound_finiteRates_iff he.measurable P.measurable_index).mp hr.1).1
  obtain ⟨B, mB, hB, b, Z, hmeas, href, hbi, hZ, hat⟩ :=
    exists_increasing_lift_label hp.continuous hm.measurable F.toHomeomorph.symm.continuous
      hi.measurable he.toMeasurePreserving hφ hbij' P.measurable_index (p.leaf hcut) hinc
  have h : FastRefinement μ g G t φ P.index b := ⟨hmeas, href, hbi, Z, hZ, hat⟩
  obtain ⟨m, hm₁, hm₂⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨m, hm₁.continuous, hm₂⟩
  obtain ⟨m', hn₁, hn₂⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨m', hn₁.continuous, hn₂⟩
  obtain ⟨⟨_, hLip⟩, _⟩ := smooth_factor F.β_le_one hp
  have hs : IncreasingSubordinate (μ.map φ) G t (b ∘ proj) :=
    ⟨hmeas.comp hp.continuous.measurable, graph_increasing hfac hbi,
      h.graph_subordinate hLip hm hid hfac hin hgraphDisk⟩
  have hr' := hg'.all_labels hs
  have hfin' := ((upperBound_finiteRates_iff he'.measurable hs.meas).mp hr'.1).1
  have ha := (hfin.isLUB he.measurable P.measurable_index).unique hr
  have hB' := (hfin'.isLUB he'.measurable hs.meas).unique hr'
  have hstep := graph_stepRate (μ := μ) hmeas hp.continuous.measurable hm.measurable hid
    he.measurable hfac
  exact ⟨P, B, mB, hB, b, p, hgen, hfin, h.of_leaf_eq hL', congrArg₂ (· - ·) ha
    (hstep.trans hB')⟩

end InvariantGraphs
