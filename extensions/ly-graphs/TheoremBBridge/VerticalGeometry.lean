import TheoremBBridge.VerticalTrace

/-!
# Local patches from immersed disks

A positive outer measure set of immersed disks suffices. At almost
every base point all such disks automatically contract on a neighborhood
of zero. The disk data involve no backward orbit estimates.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory
open RenormalisationCLT.Pesin InvariantGraphs
open LedrappierYoung.StrongArc

variable {M V : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : ℝ} {f : C1PlusHolderDiffeo I(3) M α}
    {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {Q : SmoothFrame 3 M V} {z : V →L[ℝ] ℝ}
    {U : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {arc : M → ℝ → M}

local notation "A" => 𝓘(ℝ, ℝ × ℝ)


variable [FiniteDimensional ℝ V] [MeasurableSpace M] [CompactSpace M] [BorelSpace M]
    [IsRiemannianManifold I(3) M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    {μ : Measure M} [IsProbabilityMeasure μ]
    {L : FlatLift Q f z} {hz : Transverse Q C z} {hC : InvariantTangentLine 3 f C}


/-- A single immersion through each selected center, with no contraction input. -/
def HasImmersedDisks {T : M ≃ M} {v : M → ℝ} (μ : Measure M)
    (P : CenterLift T v V) (arc : M → ℝ → M) : Prop :=
  ∃ᶠ x in ae μ, ∃ B : PlanarDisk P arc, B.chart 0 = x ∧ Measurable B.chart ∧
    ContMDiffAt A I(3) 1 B.chart 0 ∧ Function.Injective (mfderiv A I(3) B.chart 0)

set_option maxHeartbeats 1500000 in
theorem HasImmersedDisks.contracted
    (h : HasImmersedDisks μ (L.centerLift hz hC) arc)
    (he : Ergodic f μ) (hU : InvariantTangentLine 3 f U) (D : StrongArcs 3 f arc U)
    (hdom : ∀ x, lineExpansion 3 f C x ≤ lineExpansion 3 f U x)
    (hc : 0 < lineExponent 3 μ f C) :
    HasPlanarDisks μ (L.centerLift hz hC) arc := by
  obtain ⟨δ,_,hd⟩ := DiskContraction.ae_contract he hC hU hdom hc
  unfold HasImmersedDisks at h
  refine (h.and_eventually hd).mono ?_
  rintro x ⟨⟨B,hx,hm,hs,hi⟩,hb⟩
  exact ⟨B,_,div_pos hc (by norm_num : (0:ℝ)<4),hx,hm,hs,hi,δ,
    hb B.chart hx hs _ (le_max_of_le_right B.nonneg) (DiskContraction.adapted D B hs)⟩

variable [ConnectedSpace M]

set_option maxHeartbeats 1400000 in
theorem HasImmersedDisks.local_patches
    (h : HasImmersedDisks μ (L.centerLift hz hC) arc)
    (he : Ergodic f μ) (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hU : InvariantTangentLine 3 f U) (D : StrongArcs 3 f arc U)
    (hdom : ∀ x, lineExpansion 3 f C x ≤ lineExpansion 3 f U x)
    (hc : 0 < lineExponent 3 μ f C) (ha : 2 * lineExponent 3 μ f C < lineExponent 3 μ f U) :
    HasLocalPatches μ f.toHomeomorph.toEquiv arc (Q.observation hC)
      (lineExpansion 3 f C) (lineExponent 3 μ f C) V :=
  L.local_patches he hv hU hC hc ha hz (h.contracted he hU D hdom hc)

end
end LedrappierYoung.Vertical
