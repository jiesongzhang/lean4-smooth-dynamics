module

public import SmoothDynamics.GraphPacking
public import SmoothDynamicsErgodic.ReturnWindow
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Graph excursions from a positive-measure block

For each small radius a forward return supplies a pair with small
base distance and large graph distance. A path of length less than
the radius keeps the entire connecting piece inside the base ball.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Bundle Manifold
open scoped ENNReal Topology Manifold
open SmoothDynamics.GraphPacking SmoothDynamicsErgodic.ReturnWindow

namespace InvariantGraphs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X Z : Type*} [MetricSpace X] [MetricSpace Z] [ChartedSpace H X]
    [RiemannianBundle (fun x : X => TangentSpace I x)] [IsRiemannianManifold I X]
    {φ : X → Z}

include I

/-- A point in the open ball can be joined to its center within that ball.
This uses the length metric and does not require a minimizing geodesic. -/
theorem excursion_of_dist_lt {x y : X} {r L : ℝ} (hd : dist x y < r)
    (hL : L ≤ dist (φ x) (φ y)) : Excursion φ x r L := by
  have hdist : riemannianEDist I x y < ENNReal.ofReal r := by
    rw [← IsRiemannianManifold.out (I := I), edist_lt_ofReal]
    exact hd
  obtain ⟨γ, h₀, h₁, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hdist
  refine ⟨γ '' Icc (0 : ℝ) 1, isPreconnected_Icc.image γ hγ.continuousOn,
    ⟨0, left_mem_Icc.mpr zero_le_one, h₀⟩, ?_, y, ⟨1, right_mem_Icc.mpr zero_le_one, h₁⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have hseg : riemannianEDist I x (γ t) ≤ pathELength I γ 0 t :=
      riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right ht.2)) h₀ rfl ht.1
    rw [← IsRiemannianManifold.out (I := I)] at hseg
    rw [mem_ball, dist_comm]
    exact edist_lt_ofReal.mp ((hseg.trans (pathELength_mono le_rfl ht.2)).trans_lt hlen)
  · rwa [dist_comm]

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X ≃ X} {c s θ : ℝ}

/-- A multiplicative return window gives excursions at every small scale.
The partner at the return point need not be chosen measurably. -/
theorem ae_excursion_of_block (he : Ergodic f μ)
    (hc : 0 < c) (hcs : c < s) (hθ : c / s < θ)
    (hblock : ∃ N : ℕ, ∃ A : Set X, MeasurableSet A ∧ 0 < μ A ∧
      ∀ x ∈ A, ∃ y, ∀ n : ℕ, N ≤ n →
        dist (f.symm^[n] x) (f.symm^[n] y) ≤ Real.exp (-s * n) ∧
        Real.exp (-c * n) ≤ dist (φ (f.symm^[n] x)) (φ (f.symm^[n] y))) :
    ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0, Excursion φ x r (r ^ θ) := by
  obtain ⟨N, A, hm, hp, hA⟩ := hblock
  have hs := hc.trans hcs
  have hu := one_div_pos.mpr hs
  have huv : 1 / s < θ / c := by
    rw [div_lt_div_iff₀ hs hc, one_mul]
    exact (div_lt_iff₀ hs).mp hθ
  have ht : Tendsto (fun r => -Real.log r) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  filter_upwards [ae_hit he hm hp] with x hx
  filter_upwards [ht.eventually (hx _ _ hu huv),
    (ht.const_mul_atTop hu).eventually (eventually_ge_atTop (N : ℝ)), self_mem_nhdsWithin]
      with r hr hN (hr' : 0 < r)
  obtain ⟨n, hlo, hhi, hn⟩ := hr
  obtain ⟨y, hy⟩ := hA (f^[n] x) hn
  obtain ⟨hd, hφ⟩ := hy n (Nat.cast_le.mp (hN.trans hlo.le))
  have hi : Function.LeftInverse (⇑f.symm) (⇑f) := f.symm_apply_apply
  rw [hi.iterate n x] at hd hφ
  refine excursion_of_dist_lt I (hd.trans_lt ?_) (le_trans ?_ hφ)
  · rw [← Real.log_lt_log_iff (Real.exp_pos _) hr', Real.log_exp]
    rw [one_div, ← div_eq_inv_mul, div_lt_iff₀ hs] at hlo
    linarith only [hlo]
  · rw [Real.rpow_def_of_pos hr', Real.exp_le_exp]
    rw [div_mul_eq_mul_div, lt_div_iff₀ hc] at hhi
    linarith only [hhi]

end InvariantGraphs
