import PesinBridge.DGain
import PesinBridge.DFastLip
import PesinBridge.FastEntropyFormula
import PesinBridge.CLengthTopology
import PesinBridge.CLengthPair
import PesinBridge.WindowOuter
import PesinBridge.SmoothFactor

/-!
# No dimension gain forces leafwise Lipschitz bounds for a tracked graph

Only the base needs smooth Pesin theory. A fixed positive gap and an
upper growth estimate in the fibers suffice for this argument.
-/

open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold MeasureTheory ENNReal NNReal
open SmoothDynamics.Pesin RenormalisationCLT.Pesin SmoothDynamics.GraphDimension

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {k : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I(k) M]
    [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)]
    [CompactSpace M] [ConnectedSpace M] {α t a b : ℝ}

theorem ae_leafBall_in_tube (f : C1PlusHolderDiffeo I(k) M α)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ)
    (ht : 0 < t) (hta : t < a)
    (hg : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(k) f x ∩ Ici t) a) :
    ∀ᵐ x ∂μ, ∃ B > (0:ℝ), ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      leafBall f.toHomeomorph.toEquiv t ρ x ⊆ Tube f.toHomeomorph.toEquiv t (B*ρ) x := by
  obtain ⟨σ,hσ,hgap⟩ := exists_gap_below_cut f μ he ht hta hg
  obtain ⟨r,htr,hra⟩ := exists_between hta
  filter_upwards [ae_leafBall_topology f μ he ht hta hg,
    ae_tube_contraction f μ he ht hσ hgap htr hra] with x hx hy
  obtain ⟨L,hL,_,_,_,hw⟩ := hx
  obtain ⟨R,hR,C,hC,hpair⟩ := hy
  have h₀ : L.param 0 = x := hL.center
  have hx' : x ∈ Tube f.toHomeomorph.toEquiv t R x := fun n => by
    rw [dist_self]; positivity
  obtain ⟨ε,hε,hsub⟩ := (hw 0 _).mp (tube_preimage_mem_of_leafControl hL.control.choose_spec.1 hR)
  rw [h₀] at hsub
  refine ⟨C,hC,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε] with ρ hρ y hy n
  obtain ⟨w,hw',rfl⟩ := hsub (leafBall_mono hρ.2.le hy)
  exact (hpair x hx' _ hw' n).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (leafBall_dist_lt hy).le hC.le)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg htr.le) (Nat.cast_nonneg n)))
    (by positivity) (mul_nonneg hC.le hρ.1.le))

variable {Z : Type} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  {F : Z ≃ Z} {φ : M → Z} {proj : Z → M} {K : ℝ≥0}

set_option maxHeartbeats 2400000 in
theorem ae_leaf_lipschitz_of_no_gain (f : C1PlusHolderDiffeo I(k) M α)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ)
    (ht : 0 < t) (hta : t < a)
    (hg : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(k) f x ∩ Ici t) a)
    (hvol : μ ≪ (μH[(k : ℝ)] : Measure M))
    (hm : Continuous φ) (hφ : Function.Semiconj φ f F)
    (hp : LipschitzWith K proj) (hid : Function.LeftInverse proj φ)
    (hbt : b < t)
    (hvert : ∀ u e : ℝ, max 0 b < u → 0 < e →
      VerticalWindowBound μ f.toHomeomorph.toEquiv φ u e)
    (hno : lowerHD (μ.map φ) ≤ ENNReal.ofReal (k : ℝ)) :
    ∀ᵐ x ∂μ, ∃ L > (0:ℝ), ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      ∀ y ∈ leafBall f.toHomeomorph.toEquiv t ρ x, dist (φ x) (φ y) ≤ L*ρ := by
  obtain ⟨_,_,_,_,hen,P,_,_,p,hinc,hgen,hbase,_⟩ :=
    fast_entropy_of_spectrum f μ he ht hta hg hvol
  obtain ⟨u,hu,hut⟩ := exists_between (max_lt ht hbt)
  obtain ⟨c,huc,hct⟩ := exists_between hut
  obtain ⟨τ,hcτ,hτt⟩ := exists_between hct
  have hu' := (max_lt_iff.mp hu).1
  obtain ⟨e,he',he''⟩ := exists_between
    (lt_min hu' (lt_min (sub_pos.mpr huc) (sub_pos.mpr hτt)))
  obtain ⟨heu,hec,heτ⟩ := (show e < u ∧ e < c-u ∧ e < t-τ by
    simpa only [lt_min_iff] using he'')
  have hv := hvert u e hu he'
  obtain ⟨g,hg',hmet⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g,hg'.continuous,hmet⟩
  obtain ⟨_,hlip⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    f.toHomeomorph.toEquiv f.holder.1
  have hi := f.toHomeomorph.symm.continuous
  have hc := hu'.trans huc
  have ht' := hv.tracking_of_outer (τ := τ) (c := c) (p.measurable_outer he ht hlip)
    hm hφ hi (hc.trans hcτ) (by linarith) hu' he' heu.le (by linarith) (by linarith)
  have hfin := ((upperBound_finiteRates_iff he.measurable P.measurable_index).mp
    (hen.all_labels hinc).1).1
  have hs := ht'.tube_of_no_gain he hi hm hφ hp hid hc hcτ hct p hbase hgen hfin
    hvol (Nat.cast_nonneg _) hno
  filter_upwards [ae_leafBall_in_tube f μ he ht hta hg,
    hv.fast_lipschitz hm hφ ht hut (huc.trans hcτ),hs] with x hx hy hz
  obtain ⟨B,hB,hsub⟩ := hx
  obtain ⟨δ,hδ,L,hL,hest⟩ := hy
  obtain ⟨R,hR,hfast⟩ := hz
  refine ⟨L*B,mul_pos hL hB,?_⟩
  filter_upwards [hsub,Ioo_mem_nhdsGT (div_pos (lt_min hδ hR) hB)] with ρ hr hρ y hy
  have ⟨h₁,h₂⟩ := lt_min_iff.mp ((lt_div_iff₀' hB).mp hρ.2)
  rw [mul_assoc]
  exact hest _ (mul_pos hB hρ.1).le h₁ y (hr hy) (hfast _ (tube_mono h₂.le (hr hy)))

end InvariantGraphs
