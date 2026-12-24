import PesinBridge.Projection
import PesinBridge.Tube

/-!
# Local projection of backward tubes

Uniform bounds at every backward time isolate the branch through the
center. They allow the local inverse on leaf parameters to give injection
on every sufficiently small tube and coverage of a smaller base tube.
-/

open Filter Topology Set Metric Bundle Manifold
open scoped ContDiff
open SmoothDynamics.Pesin RenormalisationCLT.Pesin

namespace InvariantGraphs

section Control

variable {X U : Type*} [MetricSpace X] [NormedAddCommGroup U]
  {T : X ≃ X} {t : ℝ} {P : U → X} {e : X → U}

/-- Every parameter neighborhood covers all sufficiently small tubes. -/
theorem tube_subset_image_of_leafControl (h : LeafControl T t P e)
    {s : Set U} (hs : s ∈ 𝓝 (0 : U)) :
    ∃ R₀ > 0, ∀ R : ℝ, 0 < R → R < R₀ → Tube T t R (P 0) ⊆ P '' s := by
  obtain ⟨D, B, hD, hB, hi⟩ := h.inverse
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨min D (δ / (B + 1)), by positivity, ?_⟩
  intro R hR hsmall y hy
  obtain ⟨hd, hr⟩ := lt_min_iff.mp hsmall
  obtain ⟨he, hnorm⟩ := hi y (fun i =>
    (hy i).trans_lt (mul_lt_mul_of_pos_right hd (Real.exp_pos _)))
  refine ⟨e y, hball (mem_ball_zero_iff.mpr ?_), he⟩
  calc
    ‖e y‖ ≤ B * R := hnorm.trans (mul_le_mul_of_nonneg_left (by simpa using hy 0) hB)
    _ ≤ R * (B + 1) := by linarith
    _ < δ := (lt_div_iff₀ (by positivity : 0 < B + 1)).mp hr

/-- Each positive tube contains the image of a parameter neighborhood. -/
theorem tube_preimage_mem_of_leafControl (h : LeafControl T t P e) {R : ℝ} (hR : 0 < R) :
    P ⁻¹' Tube T t R (P 0) ∈ 𝓝 (0 : U) := by
  obtain ⟨K, _, hd⟩ := h.decay
  have hsmall : ∀ᶠ u in 𝓝 (0 : U), K * ‖u‖ < R :=
    (continuousAt_const.mul continuousAt_id.norm).eventually_lt_const (by simpa using hR)
  filter_upwards [hd, hsmall] with u hu hs
  exact fun i => (hu i).trans (mul_le_mul_of_nonneg_right hs.le (Real.exp_pos _).le)

end Control

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle (fun y : N => TangentSpace I(d) y)]
  [RiemannianBundle (fun y : M => TangentSpace I(k) y)]
  {α β t : ℝ} {proj : N → M} {F : N ≃ N} {f : M ≃ M} {z : N} {x : M}
  {P : ImmersedLeaf I(d) N β} {L : ImmersedLeaf I(k) M α}

/-- Local invertibility in leaf parameters gives a two-radius statement
expressed entirely in the ambient dynamics. -/
theorem DiskProjection.tubeGood (h : DiskProjection proj P L)
    (hP : FastDisk I(d) F t z P) (hL : FastDisk I(k) f t x L) (hx : proj z = x) :
    ∃ R₀ > 0, ∀ R : ℝ, 0 < R → R < R₀ →
      ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r < r₀ → TubeGood f F proj t R r z := by
  obtain ⟨_, hu, _⟩ := hP.control
  obtain ⟨_, hd, _⟩ := hL.control
  obtain ⟨_, ⟨g, rfl, hs, h0, _, _, hi, _⟩, hg⟩ := h.lift
  let s := g.source ∩ {u | L.param (g u) = proj (P.param u)}
  have hs₀ : s ∈ 𝓝 0 := inter_mem (g.open_source.mem_nhds hs) hg
  obtain ⟨R₀, hpos, hcover⟩ := tube_subset_image_of_leafControl hu hs₀
  refine ⟨R₀, hpos, ?_⟩
  intro R hR hR₀
  have hsur : P.param ⁻¹' Tube F t R (P.param 0) ∈ 𝓝 0 :=
    tube_preimage_mem_of_leafControl hu hR
  have hinv : g.symm 0 = 0 := by rw [← h0, g.left_inv hs]
  have ht : g.target ∩ g.symm ⁻¹' (s ∩ P.param ⁻¹' Tube F t R (P.param 0)) ∈ 𝓝 0 := by
    refine inter_mem (g.open_target.mem_nhds (h0 ▸ g.map_source hs)) (hi.continuousAt ?_)
    rw [hinv]
    exact inter_mem hs₀ hsur
  obtain ⟨r₀, hrpos, hbase⟩ := tube_subset_image_of_leafControl hd ht
  refine ⟨r₀, hrpos, ?_⟩
  intro r hr hr₀
  have hc : P.param 0 = z := hP.center
  have hc' : L.param 0 = x := hL.center
  unfold TubeGood
  rw [hx, ← hc, ← hc']
  constructor
  · intro y hy w hw heq
    obtain ⟨u, hu, rfl⟩ := hcover R hR hR₀ hy
    obtain ⟨v, hv, rfl⟩ := hcover R hR hR₀ hw
    exact congrArg P.param (g.injOn hu.1 hv.1 (L.injective (hu.2.trans (heq.trans hv.2.symm))))
  · intro y hy
    obtain ⟨v, ⟨hv, hv', hvR⟩, rfl⟩ := hbase r hr hr₀ hy
    exact ⟨P.param (g.symm v), hvR, hv'.2.symm.trans (congrArg L.param (g.right_inv hv))⟩

end InvariantGraphs
