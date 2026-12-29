import TheoremBBridge.VerticalCenter

/-!
# Uniform bounds for fiber derivatives in a compact family

The partial derivative in a vector variable is evaluated on a vertical
tangent vector of the product. Its norm varies continuously on every
compact subset of the differentiability locus.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

variable {d k : ℕ} {N M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) 1 M] [MetricSpace N] [ChartedSpace E(d) N]
    [IsManifold I(d) 1 N] [RiemannianBundle TX(d,N)]
    [IsContinuousRiemannianBundle E(d) TX(d,N)]

/-- A vector tangent to the second factor of the product. -/
def partialVector (k : ℕ) {M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) 1 M] (p : M × E(k) × E(k)) :
    TangentBundle (I(k).prod I(k)) (M × E(k)) :=
  ⟨(p.1, p.2.1), ((0 : TangentSpace I(k) p.1), (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.2.1).symm p.2.2)⟩

theorem continuous_partialVector : Continuous (partialVector k (M := M)) := by
  have hz : Continuous (zeroSection E(k) TX(k,M)) :=
    Bundle.Trivialization.continuous_zeroSection ℝ
  have hv : Continuous (fun p : E(k) × E(k) =>
      (⟨p.1, (NormedSpace.fromTangentSpace p.1).symm p.2⟩ : TangentBundle I(k) E(k))) :=
    (tangentBundleModelSpaceHomeomorph I(k)).symm.continuous
  have hp := (contMDiff_equivTangentBundleProd_symm (n := 0)
    (I := I(k)) (I' := I(k)) (M := M) (M' := E(k))).continuous
  exact hp.comp (hz.prodMap hv)

private theorem continuous_tangent_norm :
    Continuous (fun v : TangentBundle I(d) N => ‖v.2‖) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  have h : ContinuousAt (fun w : TangentBundle I(d) N =>
      (⟨w.1, w.2⟩ : TangentBundle I(d) N)) v := continuousAt_id
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
    (h.inner_bundle h).sqrt

variable {G : M × E(k) → N}

omit [IsContinuousRiemannianBundle E(d) TX(d,N)] [IsManifold I(d) 1 N] [RiemannianBundle TX(d,N)] in
theorem partial_derivative (p : M × E(k) × E(k))
    (hG : MDifferentiableAt (I(k).prod I(k)) I(d) G (p.1, p.2.1)) :
    rayDerivative d (fun v => G (p.1, v)) p.2.1 p.2.2 =
      (tangentMap (I(k).prod I(k)) I(d) G (partialVector k p)).2 := by
  change rayDerivative d (G ∘ fun v => (p.1, v)) p.2.1 p.2.2 = _
  unfold rayDerivative
  rw [mfderiv_comp p.2.1 hG (mdifferentiableAt_const.prodMk mdifferentiableAt_id),
    mfderiv_prod_right]
  rfl

/-- On a compact family of unit spheres, partial derivatives have a common
operator norm bound. -/
theorem compact_partial_bound {K : Set M} (hK : IsCompact K)
    (hG : ∀ x ∈ K, ∀ u, ‖u‖ = 1 → ContMDiffAt (I(k).prod I(k)) I(d) 1 G (x, u)) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ K, ∀ u, ‖u‖ = 1 →
      ‖rayDerivative d (fun v => G (x, v)) u‖ ≤ B := by
  let S := Metric.sphere (0 : E(k)) 1
  have hs : IsCompact S := isCompact_sphere _ _
  let A := tangentMap (I(k).prod I(k)) I(d) G ∘ partialVector k
  have hc : ContinuousOn (fun p => ‖(A p).2‖) (K ×ˢ (S ×ˢ S)) := by
    intro p hp
    have hu : ‖p.2.1‖ = 1 := by simpa [S, Metric.mem_sphere] using hp.2.1
    have hg := hG _ hp.1 _ hu
    have ht := hg.continuousAt_tangentMap (x₀ := partialVector k p) le_rfl
    exact (continuous_tangent_norm.continuousAt.comp
      (ht.comp continuous_partialVector.continuousAt)).continuousWithinAt
  obtain ⟨B, hb⟩ := (hK.prod (hs.prod hs)).bddAbove_image hc
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _), fun x hx u hu => ?_⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (zero_le_one.trans (le_max_left 1 B))
  intro w hw
  let p : M × E(k) × E(k) := (x, u, w)
  have hp : p ∈ K ×ˢ (S ×ˢ S) :=
    ⟨hx, by simpa [S, Metric.mem_sphere] using hu, by simpa [S, Metric.mem_sphere] using hw⟩
  rw [partial_derivative p ((hG _ hx _ hu).mdifferentiableAt one_ne_zero)]
  exact (hb (mem_image_of_mem _ hp)).trans (le_max_right _ _)

end
end LedrappierYoung.Vertical
