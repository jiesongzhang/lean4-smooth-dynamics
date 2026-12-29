import PesinBridge.PairCoordinates
import PesinBridge.InitialTangent
import PesinBridge.TubeLocal

/-!
# Tangent variation on a physical tube

The inverse leaf coordinate converts a bound in the ambient metric
into a bound on the parameter. Restricting the tube also keeps this
parameter inside the neighborhood of the initial tangent comparison.
-/

open Set MeasureTheory Bundle Manifold Filter Topology
open scoped ContDiff Manifold
open RenormalisationCLT.Pesin RenormalisationCLT.Pesin.Maldonado

namespace InvariantGraphs.PairAtlas

local notation "I(" d ")" => 𝓘(ℝ, Eu d)

variable {k : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (Eu k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I(k) x)]
    [MeasurableSpace M] {μ : Measure M} {α : ℝ} {C : CollaredTangentAtlas I(k) μ}

/-- The two relative estimates for the initial tangent vectors hold on
a whole backward tube about the center of the fast disk. -/
theorem initial_window (A : PairAtlas C) {x : M} {t : ℝ} {L : ImmersedLeaf I(k) M α}
    {T : M ≃ M} (hα : 0 < α) (hα' : α ≤ 1) (hL : FastDisk I(k) T t x L) :
    ∃ r B : ℝ, 0 < r ∧ 0 ≤ B ∧ ∀ w ∈ Tube T t r x, ∃ u, L.param u = w ∧
      ∀ v : Eu L.dim,
        let p := fderiv ℝ (extChartAt I(k) (A.c x x) ∘ L.param) 0 v
        let q := fderiv ℝ (extChartAt I(k) (A.c x w) ∘ L.param) u v
        ‖p - q‖ ≤ B * dist x w ^ α * ‖p‖ ∧ ‖p - q‖ ≤ B * dist x w ^ α * ‖q‖ := by
  have hx : L.param 0 = x := hL.center
  subst x
  obtain ⟨e, hctrl, _⟩ := hL.control
  obtain ⟨D, K, hD, hK, hi⟩ := hctrl.inverse
  obtain ⟨B, hB, hrel⟩ := initial_tangent L hα hα' (A.c (L.param 0))
    (A.locally_same _) (A.source _ _) hK
  obtain ⟨R, hR, hcover⟩ := tube_subset_image_of_leafControl hctrl hrel
  obtain ⟨r, hr, hsmall⟩ := exists_between (lt_min hR hD)
  obtain ⟨hrR, hrD⟩ := lt_min_iff.mp hsmall
  refine ⟨r, B, hr, hB, fun w hw => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hcover r hr hrR hw
  obtain ⟨he, hbound⟩ := hi _ fun i =>
    (hw i).trans_lt (mul_lt_mul_of_pos_right hrD (Real.exp_pos _))
  rw [L.injective he] at hbound
  exact ⟨u, rfl, hu hbound⟩

end InvariantGraphs.PairAtlas
