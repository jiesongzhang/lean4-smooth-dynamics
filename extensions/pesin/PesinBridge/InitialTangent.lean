import RenormalisationCLT.Pesin.Defs.Unstable
import RenormalisationCLT.Pesin.Unstable.ManifoldHolderCalculus
import RenormalisationCLT.Pesin.Unstable.ChartsTransition

/-!
# Initial tangent comparison on an immersed leaf

An ordinary chart fixed near the base point gives a Hölder field of
plaque differentials. Injectivity at the origin supplies a uniform
lower bound there and, by perturbation, at nearby parameters.
-/

open Filter Set Topology Manifold
open scoped ContDiff Manifold
open RenormalisationCLT.Pesin RenormalisationCLT.PesinUnstable.Charts

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

variable {k : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] {α : ℝ}

/-- A change of target chart preserves the Hölder exponent of the
derivative of an immersed plaque. -/
theorem locHolderAt_fderiv_plaque (L : ImmersedLeaf I(k) M α)
    (hα : 0 < α) (hα' : α ≤ 1) {c : M} (hx : L.param 0 ∈ (extChartAt I(k) c).source) :
    LocHolderAt (fderiv ℝ (extChartAt I(k) c ∘ L.param)) α 0 := by
  let x := L.param 0
  let g := extChartAt I(k) x ∘ L.param
  have hg : ContDiffAt ℝ 1 g 0 :=
    contMDiffAt_iff_contDiffAt.mp (contMDiffAt_extChartAt.comp _ (L.holder.1 0))
  have hg' : LocHolderAt (fderiv ℝ g) α 0 := by
    have h := (isC1PlusHolder_iff_locHolderAt.mp L.holder).2 0
    rw [writtenInExtChartAt, extChartAt_model_space_eq_id] at h
    exact h
  let F := RenormalisationCLT.PesinUnstable.Charts.trans I(k) x c
  have hF : ContDiffAt ℝ 2 F (g 0) := contDiffAt_trans (mem_trans_source' hx)
  have hF' : LocHolderAt (fderiv ℝ F) α (g 0) :=
    LocHolderAt.of_contDiffAt (hF.fderiv_right (by norm_num)) hα'
  refine (LocHolderAt.fderiv_comp hα.le (hF.of_le (by norm_num)) hg hF' hg').congr ?_
  apply Filter.EventuallyEq.fderiv
  filter_upwards [L.holder.1.continuous.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := I(k)) (L.param 0))] with u hu
  exact congrArg (extChartAt I(k) c) ((extChartAt I(k) x).left_inv hu)

theorem injective_fderiv_plaque (L : ImmersedLeaf I(k) M α)
    {c : M} (hx : L.param 0 ∈ (extChartAt I(k) c).source) :
    Function.Injective (fderiv ℝ (extChartAt I(k) c ∘ L.param) 0) := by
  have hi : Function.Injective (mfderiv I(L.dim) I(k) (extChartAt I(k) c ∘ L.param) 0) := by
    rw [mfderiv_comp _ (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I(k) c]))
      ((L.holder.1 0).mdifferentiableAt one_ne_zero)]
    exact (isInvertible_mfderiv_extChartAt hx).injective.comp (L.immersion 0)
  rw [mfderiv_eq_fderiv] at hi
  exact hi

/-- A Hölder family of linear maps injective at zero has local Hölder
variation relative to either of the two output vectors. -/
theorem relative_locHolderAt {d m : ℕ} {p : E(d) → E(d) →L[ℝ] E(m)}
    (hα : 0 < α) (hp : LocHolderAt p α 0) (hi : Function.Injective (p 0))
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ u in 𝓝 (0 : E(d)), ∀ r : ℝ, 0 ≤ r → ‖u‖ ≤ K * r →
      ∀ v : E(d), ‖p 0 v - p u v‖ ≤ C * r ^ α * ‖p 0 v‖ ∧
        ‖p 0 v - p u v‖ ≤ C * r ^ α * ‖p u v‖ := by
  obtain ⟨B, _, hB⟩ := (p 0).toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨D, hD, W, hW, h⟩ := hp
  have hc : Continuous (fun u : E(d) => D * ‖u‖ ^ α * (B : ℝ)) :=
    (continuous_const.mul ((Real.continuous_rpow_const hα.le).comp continuous_norm)).mul
      continuous_const
  have hs : ∀ᶠ u in 𝓝 (0 : E(d)), D * ‖u‖ ^ α * (B : ℝ) < 1 / 2 :=
    hc.continuousAt.eventually_lt_const (by simp [Real.zero_rpow hα.ne'])
  refine ⟨2 * D * K ^ α * (B : ℝ), by positivity, ?_⟩
  filter_upwards [hW, hs] with u hu hs
  intro r hr hru v
  have hv : ‖v‖ ≤ (B : ℝ) * ‖p 0 v‖ := hB.le_mul_norm (map_zero _) v
  have hdiff : ‖p 0 - p u‖ ≤ D * ‖u‖ ^ α := by
    simpa only [zero_sub, norm_neg] using h 0 (mem_of_mem_nhds hW) u hu
  have hvar : ‖p 0 v - p u v‖ ≤ D * ‖u‖ ^ α * (B : ℝ) * ‖p 0 v‖ := by
    rw [mul_assoc (D * _)]
    exact ((p 0 - p u).le_opNorm v).trans (mul_le_mul hdiff hv (norm_nonneg _) (by positivity))
  have hb : ‖p 0 v‖ ≤ 2 * ‖p u v‖ := by
    have he := hvar.trans (mul_le_mul_of_nonneg_right hs.le (norm_nonneg _))
    linarith [norm_le_norm_sub_add (p 0 v) (p u v)]
  have hcoeff : D * ‖u‖ ^ α * (B : ℝ) ≤ D * K ^ α * (B : ℝ) * r ^ α := by
    have he := Real.rpow_le_rpow (norm_nonneg _) hru hα.le
    rw [Real.mul_rpow hK hr] at he
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hD)
      B.coe_nonneg).trans_eq (by ring)
  have hfin {w : ℝ} (hw : ‖p 0 v‖ ≤ 2 * w) :
      ‖p 0 v - p u v‖ ≤ 2 * D * K ^ α * (B : ℝ) * r ^ α * w :=
    hvar.trans ((mul_le_mul hcoeff hw (norm_nonneg _) (by positivity)).trans_eq (by ring))
  exact ⟨hfin (by linarith [norm_nonneg (p 0 v)]), hfin hb⟩

/-- Initial tangent vectors in a locally constant choice of charts.
The parameter-to-distance bound is supplied by the inverse leaf chart. -/
theorem initial_tangent (L : ImmersedLeaf I(k) M α) (hα : 0 < α) (hα' : α ≤ 1)
    (c : M → M) (hc : ∀ᶠ y in 𝓝 (L.param 0), c y = c (L.param 0))
    (hx : L.param 0 ∈ (extChartAt I(k) (c (L.param 0))).source) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ u in 𝓝 (0 : E(L.dim)),
      ‖u‖ ≤ K * dist (L.param 0) (L.param u) → ∀ v : E(L.dim),
        ‖fderiv ℝ (extChartAt I(k) (c (L.param 0)) ∘ L.param) 0 v -
          fderiv ℝ (extChartAt I(k) (c (L.param u)) ∘ L.param) u v‖ ≤
          C * dist (L.param 0) (L.param u) ^ α *
            ‖fderiv ℝ (extChartAt I(k) (c (L.param 0)) ∘ L.param) 0 v‖ ∧
        ‖fderiv ℝ (extChartAt I(k) (c (L.param 0)) ∘ L.param) 0 v -
          fderiv ℝ (extChartAt I(k) (c (L.param u)) ∘ L.param) u v‖ ≤
          C * dist (L.param 0) (L.param u) ^ α *
            ‖fderiv ℝ (extChartAt I(k) (c (L.param u)) ∘ L.param) u v‖ := by
  obtain ⟨C, hC, hrel⟩ := relative_locHolderAt hα
    (locHolderAt_fderiv_plaque L hα hα' hx) (injective_fderiv_plaque L hx) hK
  refine ⟨C, hC, ?_⟩
  filter_upwards [hrel, L.holder.1.continuous.continuousAt.eventually hc] with u hu he
  rw [he]
  exact hu _ dist_nonneg

end InvariantGraphs
