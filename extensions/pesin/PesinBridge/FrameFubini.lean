import PesinBridge.AlignedBox
import PesinBridge.ReturnScale
import PesinBridge.ReturnAnchors
import PesinBridge.ChartPairs
import PesinBridge.ReturnChart
import PesinBridge.FubiniCharts
import PesinBridge.ReturnRealization

/-!
# Absolute continuity of fast leaves from adapted frames

The frame and cutoff radius need only be controlled at the two ends of
a finite orbit. A common chart is selected by the outer measure argument.
-/

open Filter Topology Set MeasureTheory Bundle Manifold Metric
open scoped ContDiff Manifold MeasureTheory
open SmoothDynamics.Pesin RenormalisationCLT.Pesin RenormalisationCLT.Pesin.Maldonado

namespace InvariantGraphs

local notation "I(" d ")" => 𝓘(ℝ, Eu d)

variable {k du : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (Eu k) M]
  [MeasurableSpace M] {α τ a σ ε t : ℝ}
  [IsManifold I(k) ∞ M] [BorelSpace M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I(k) x)]
  [IsContMDiffRiemannianBundle I(k) ∞ (Eu k) (fun x : M ↦ TangentSpace I(k) x)]
  [IsRiemannianManifold I(k) M]

set_option maxHeartbeats 3600000 in
theorem fastFubini_of_frames (f : C1PlusHolderDiffeo I(k) M α)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ)
    {C : CollaredTangentAtlas I(k) μ} {J : Eu k ≃L[ℝ] Eu k}
    (D : GapLinearData f.toDiffeomorph.toHomeomorph.toMeasurableEquiv μ
      (C.coordinates.matrixDerivative J f.toDiffeomorph) σ a ε du (k-du))
    (hbase : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, L.dim = du ∧
      FastDisk I(k) f.toHomeomorph.toEquiv τ x L)
    (hcut : ∀ᵐ x ∂μ, ∀ R : ℝ, Tube f.toHomeomorph.toEquiv τ R x ⊆
      FastLeaf f.toHomeomorph.toEquiv τ x)
    (hvol : μ ≪ (μH[(k : ℝ)] : Measure M))
    (hε : 0 < ε) (hη : 0 ≤ ε / (α / 2)) (ht : ε / (α / 2) + ε ≤ t)
    (hg : max 0 (σ + ε) < t) (hs : t + ε < τ) (ha : τ < a - ε) :
    FastFubini μ f.toHomeomorph.toEquiv τ du := by
  classical
  let T := f.toHomeomorph.toEquiv
  have hi : Continuous T.symm := f.toHomeomorph.symm.continuous
  obtain ⟨g, hgm, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ (Eu k) (fun x : M ↦ TangentSpace I(k) x)).exists_contMDiff
  let : IsContinuousRiemannianBundle (Eu k) (fun x : M ↦ TangentSpace I(k) x) :=
    ⟨g, hgm.continuous, hmetric⟩
  obtain ⟨L₀, hlip⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff T f.holder.1
  obtain ⟨x₀, hx₀⟩ := (show ∀ᵐ x ∂μ, x ∈ D.data.reg from
    ae_iff.mpr D.data.measure_reg_compl).exists
  let : Nonempty M := ⟨x₀⟩
  have hta : t < a - ε := (lt_add_of_pos_right _ hε).trans (hs.trans ha)
  obtain ⟨K, hK, hseq⟩ := D.exists_gap_sequences f.holder f.β_pos f.β_le_one
  obtain ⟨δ₁, h₁, hcone⟩ := GapSequence.exists_cone_error hg hta
  obtain ⟨δ₂, h₂, hpatch⟩ := exists_uniform_patches du (k-du) hK (hg.trans hta) hg
  obtain ⟨δ, hδ, hd⟩ := exists_between (lt_min h₁ h₂)
  obtain ⟨hl, ha'⟩ := hcone δ ⟨hδ, (lt_min_iff.mp hd).1⟩
  have hp := hpatch δ ⟨hδ, (lt_min_iff.mp hd).2⟩ (α/2) (half_pos f.β_pos)
  obtain ⟨B, hB, ρ, hm, hρ, htemp, hS⟩ := hseq δ hδ
  obtain ⟨r, hr, L, hL, hpair⟩ := D.exists_chart_pairs
  obtain ⟨j, d, h, U, W, hh, hU, hW, hpos, hgood, P, P', _, _, _, _, hP, hP', hc⟩ :=
    D.exists_return_scale hm (fun x => (hρ x).1)
  obtain ⟨R, hR, hsmall, hmargin⟩ :=
    GapLinearData.Realizes.exists_scale hB hU hL hr hh
  let e (x : M) := if hx : x ∈ D.data.reg then D.coord ⟨x,hx⟩ else D.coord ⟨x₀,hx₀⟩
  have hw : W ⊆ interior (closedBall (C.centre j) d) := by
    intro x hx
    exact mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (closedBall_mem_nhds _ hh) (hgood x hx).2.2.2.2)
  obtain ⟨b, Q, hdom, heq, hb, hq⟩ := exists_aligned_box f μ hbase hcut
    (isCompact_closedBall _ _) hpos hW hw hP hP' hc e
  let G := {x | ‖Q.comp (e x).toContinuousLinearMap -
    ContinuousLinearMap.id ℝ (Coord du (k-du))‖ ≤ 1 / 4}
  obtain ⟨V, hv, hvc, hvp, hreturn⟩ :=
    exists_return_anchors (G := G) hi b.compactA b.pos hq
  refine b.fastFubini_of_charts he hi hlip hvol (le_add_of_nonneg_right hε.le) hs
    (le_max_left 1 (max L (L * U))) hR hl ha' (fun G hG => hp G hG.le) hv hvc hvp ?_
  intro x hx n hn
  obtain ⟨z, ⟨⟨hz, hz'⟩, hG⟩, hwindow⟩ :=
    OrbitWindow.of_closure hi (hreturn x hx n hn) hR t n
  obtain ⟨hreg, hj, hk, hbound, hF⟩ := hgood z (hb hz)
  have hk' := (hgood (T.symm^[n] z) (hb hz')).2.2.1
  let z' : D.data.reg := ⟨z,hreg⟩
  have hQ : ‖Q.comp (D.coord z').toContinuousLinearMap -
      ContinuousLinearMap.id ℝ (Coord du (k-du))‖ ≤ 1 / 4 := by
    change ‖Q.comp (e z).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 4 at hG
    simpa only [e, dite_eq_left hreg] using hG
  obtain ⟨S, hβ, ⟨A⟩⟩ := hS z'
  rw [hdom, funext heq]
  exact A.return_chart Q hj hQ hβ hB hR hε hη ht (fun w => (htemp w).2)
    hk hk' hbound hF hsmall hmargin hwindow hL hpair

end InvariantGraphs
