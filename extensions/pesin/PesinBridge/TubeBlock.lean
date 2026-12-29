import PesinBridge.CompactBlock
import PesinBridge.Germ

/-!
# A compact block of centers with a uniform gap between tube radii

On the distinguished branch of a fast disk the inverse coordinate is
controlled by ambient distance from the center. Rational radii and the
support of restricted measures make the estimate uniform on a compact
set of positive measure, without any measurable choice of disks.
-/

open Filter Topology MeasureTheory Metric Set Bundle Manifold
open scoped ContDiff
open SmoothDynamics.Pesin RenormalisationCLT.Pesin

namespace InvariantGraphs

variable {X : Type*} [MetricSpace X] {f : X ≃ X} {t : ℝ}

/-- On a sufficiently wide tube the inverse coordinate recovers the
point, and a small ambient distance puts it in a narrower tube. -/
theorem exists_tube_gap_of_leafControl {U : Type*} [NormedAddCommGroup U]
    {P : U → X} {e : X → U} (h : LeafControl f t P e) {c : ℝ} (hc : 0 < c) :
    ∃ R δ : ℚ, 0 < (R : ℝ) ∧ 0 < (δ : ℝ) ∧ ∀ y : X,
      y ∈ Tube f t (c * R) (P 0) ∧ dist (P 0) y ≤ (δ : ℝ) → y ∈ Tube f t R (P 0) := by
  obtain ⟨D, B, hD, hB, hinv⟩ := h.inverse
  obtain ⟨R, hR, hRD⟩ := exists_rat_btwn (div_pos hD hc)
  have hcR : c * (R : ℝ) < D := (lt_div_iff₀' hc).mp hRD
  obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.mp (tube_preimage_mem_of_leafControl h hR)
  have hB' : 0 < B + 1 := by positivity
  obtain ⟨δ, hδ, hδs⟩ := exists_rat_btwn (div_pos hs hB')
  refine ⟨R, δ, hR, hδ, ?_⟩
  rintro y ⟨hy, hd⟩
  obtain ⟨he, hn⟩ := hinv y (fun i =>
    (hy i).trans_lt (mul_lt_mul_of_pos_right hcR (Real.exp_pos _)))
  have hy' : e y ∈ ball (0 : U) s := by
    rw [mem_ball_zero_iff]
    exact hn.trans_lt ((mul_le_mul_of_nonneg_left hd hB).trans_lt
      ((mul_lt_mul_of_pos_right (lt_add_one B) hδ).trans ((lt_div_iff₀' hB').mp hδs)))
  have hh : P (e y) ∈ Tube f t R (P 0) := hball hy'
  rwa [he] at hh

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- The gap condition at fixed radii is Borel in the center. -/
theorem measurableSet_tube_gap (hi : Continuous f.symm) (t c R δ : ℝ) :
    MeasurableSet {x : X | ∀ y : X, y ∈ Tube f t (c * R) x ∧ dist x y ≤ δ →
      y ∈ Tube f t R x} := by
  have hd : IsClosed {p : X × X | dist p.1 p.2 ≤ δ} :=
    isClosed_le continuous_dist continuous_const
  exact (isGδ_fiber_subset ((isClosed_tube hi t (c * R)).inter hd)
    (isClosed_tube hi t R).isGδ).measurableSet

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

variable {d : ℕ} [ChartedSpace E(d) X] [IsManifold I(d) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace I(d) x)] {α : ℝ}

/-- A fixed enlargement factor works uniformly on a positive compact block. -/
theorem exists_tube_block_of_factor (hi : Continuous f.symm)
    (hg : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(d) X α, FastDisk I(d) f t x L)
    {c : ℝ} (hc : 0 < c) :
    ∃ (R : ℝ) (A : Set X), 0 < R ∧ IsCompact A ∧ 0 < μ A ∧
      ∀ x ∈ A, ∀ y ∈ A, y ∈ Tube f t (c * R) x → y ∈ Tube f t R x := by
  let S (R δ : ℚ) := {x : X | ∀ y : X,
    y ∈ Tube f t (c * R) x ∧ dist x y ≤ (δ : ℝ) → y ∈ Tube f t R x}
  have hm (R δ : ℚ) : MeasurableSet (S R δ) := measurableSet_tube_gap hi t c R δ
  have hall := ae_all_iff.mpr fun R : ℚ => ae_all_iff.mpr fun δ : ℚ =>
    ae_positive_compact_patch (μ := μ) (hm R δ)
  obtain ⟨x, ⟨L, hL⟩, hx⟩ := (hg.and hall).exists
  obtain ⟨_, hctrl, _⟩ := hL.control
  obtain ⟨R, δ, hR, hδ, hgap⟩ := exists_tube_gap_of_leafControl hctrl hc
  have hcenter : L.param 0 = x := hL.center
  rw [hcenter] at hgap
  obtain ⟨A, hA, hAc, hApos⟩ := hx R δ hgap (δ / 2) (half_pos hδ)
  refine ⟨R, A, hR, hAc, hApos, ?_⟩
  intro u hu v hv hwide
  refine (hA hu).2 v ⟨hwide, ?_⟩
  have hu' := mem_ball.mp (hA hu).1
  have hv' := mem_ball.mp (hA hv).1
  exact (dist_triangle_right u v x).trans (by linarith)

/-- On the selected block a tenfold tube meets no additional centers. -/
theorem exists_tube_block (hi : Continuous f.symm)
    (hg : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(d) X α, FastDisk I(d) f t x L) :
    ∃ (R : ℝ) (A : Set X), 0 < R ∧ IsCompact A ∧ 0 < μ A ∧
      ∀ x ∈ A, ∀ y ∈ A, y ∈ Tube f t (10 * R) x → y ∈ Tube f t R x :=
  exists_tube_block_of_factor hi hg (by norm_num : (0 : ℝ) < 10)

end InvariantGraphs
