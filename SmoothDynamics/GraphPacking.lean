/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Graph oscillation and lower box dimension

For each base point where a connected piece of a section oscillates, the
distance to its center sweeps out an interval. Each covering ball contributes
at most twice its radius to this interval and only at centers in the enlarged
projection of that ball. Integrating these contributions gives a covering
bound without a selection of separated centers. No measurability of the
oscillation or the connected pieces is needed.
-/

@[expose] public section

open MeasureTheory Filter Metric Set
open scoped ENNReal NNReal Topology

namespace SmoothDynamics.GraphPacking

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  {f : X → Y} {p : Y → X} {K : ℝ≥0} {r L : ℝ} {F : Finset Y}

/-- Every sufficiently small finite cover by closed balls, with centers
anywhere in the ambient space, has cardinality at least a constant times
the indicated inverse power of the radius. -/
def CoverGrowth (s : Set Y) (q : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ F : Finset Y,
    (∀ y ∈ s, ∃ z ∈ F, dist y z ≤ r) → c * r ^ (-q) ≤ (F.card : ℝ)

/-- Lower box dimension in its critical-exponent formulation. -/
noncomputable def lowerBoxDim (s : Set Y) : ℝ≥0∞ :=
  ⨆ (q : ℝ) (_ : CoverGrowth s q), ENNReal.ofReal q

theorem CoverGrowth.le_lowerBoxDim {s : Set Y} {q : ℝ} (h : CoverGrowth s q) :
    ENNReal.ofReal q ≤ lowerBoxDim s :=
  le_iSup₂_of_le q h le_rfl

/-- Minimum number of closed balls needed to cover a totally bounded set.
The natural infimum returns zero when no finite cover exists. -/
noncomputable def minCoverCard (s : Set Y) (r : ℝ) : ℕ :=
  sInf {n : ℕ | ∃ F : Finset Y, F.card = n ∧ ∀ y ∈ s, ∃ z ∈ F, dist y z ≤ r}

theorem minCoverCard_le {s : Set Y} (hc : ∀ y ∈ s, ∃ z ∈ F, dist y z ≤ r) :
    minCoverCard s r ≤ F.card :=
  Nat.sInf_le ⟨F, rfl, hc⟩

theorem exists_minCover {s : Set Y} (hs : TotallyBounded s) (hr : 0 < r) :
    ∃ F : Finset Y, F.card = minCoverCard s r ∧ ∀ y ∈ s, ∃ z ∈ F, dist y z ≤ r := by
  obtain ⟨S, hS, hcov⟩ := Metric.totallyBounded_iff.mp hs r hr
  let A := {n : ℕ | ∃ F : Finset Y, F.card = n ∧ ∀ y ∈ s, ∃ z ∈ F, dist y z ≤ r}
  have ha : A.Nonempty := by
    refine ⟨_, hS.toFinset, rfl, fun y hy => ?_⟩
    obtain ⟨z, hz, hzy⟩ := mem_iUnion₂.mp (hcov hy)
    exact ⟨z, hS.mem_toFinset.mpr hz, (mem_ball.mp hzy).le⟩
  exact Nat.sInf_mem ha

/-- On a totally bounded set the critical exponent agrees with the usual
logarithmic liminf, allowing infinite dimension. -/
theorem lowerBoxDim_eq_liminf {s : Set Y} (hs : TotallyBounded s) :
    lowerBoxDim s = liminf (fun r : ℝ =>
      ENNReal.ofReal (Real.log (minCoverCard s r) / -Real.log r)) (𝓝[>] 0) := by
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0 : ℝ) 1 :=
    (nhdsGT_basis 0).eventually_iff.mpr ⟨1, one_pos, fun _ hr => hr⟩
  apply le_antisymm
  · refine iSup₂_le fun q hq => ?_
    obtain ⟨c, hc, hg⟩ := hq
    have ht : Tendsto (fun r => ENNReal.ofReal (q - Real.log c / Real.log r))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal q)) := by
      have ht' := tendsto_const_nhds (x := q) |>.sub
        (Real.tendsto_log_nhdsGT_zero.const_div_atBot (Real.log c))
      simpa only [sub_zero, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp ht'
    apply (le_liminf_iff).mpr
    intro b hb
    filter_upwards [hsmall, hg, ht.eventually (lt_mem_nhds hb)] with r hr hgr hb'
    refine lt_of_lt_of_le hb' (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨F, hF, hcov⟩ := exists_minCover hs hr.1
    have hcard := hgr F hcov
    rw [hF] at hcard
    have hlog := Real.log_le_log (mul_pos hc (Real.rpow_pos_of_pos hr.1 _)) hcard
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hr.1 _).ne', Real.log_rpow hr.1] at hlog
    have hn := Real.log_neg hr.1 hr.2
    rw [le_div_iff₀ (neg_pos.mpr hn)]
    rw [sub_mul, div_mul_eq_mul_div, mul_neg, mul_neg, neg_div, mul_div_cancel_right₀ _ hn.ne]
    linarith
  · by_contra! h
    obtain ⟨q, hq, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    apply h1.not_ge
    apply CoverGrowth.le_lowerBoxDim
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [hsmall, eventually_lt_of_lt_liminf h2] with r hr hb
    intro F hF
    have hlog := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq).mp hb
    have hpos : 0 < (minCoverCard s r : ℝ) := by
      by_contra! hzero
      rw [le_antisymm hzero (Nat.cast_nonneg _), Real.log_zero, zero_div] at hlog
      exact hlog.not_ge hq
    refine le_trans ?_ (Nat.cast_le.mpr (minCoverCard_le hF))
    rw [one_mul, ← Real.log_le_log_iff (Real.rpow_pos_of_pos hr.1 _) hpos, Real.log_rpow hr.1]
    rw [lt_div_iff₀ (neg_pos.mpr (Real.log_neg hr.1 hr.2))] at hlog
    simpa only [neg_mul, mul_neg] using hlog.le

/-- A connected piece of the graph in a base ball reaches height at least
`L`, measured in the ambient metric. The piece may depend on the radius. -/
def Excursion (f : X → Y) (x : X) (r L : ℝ) : Prop :=
  ∃ U : Set X, IsPreconnected U ∧ x ∈ U ∧ U ⊆ ball x r ∧ ∃ y ∈ U, L ≤ dist (f y) (f x)

/-- A strict lower bound on the supremum suffices. The oscillation need
not be attained on the connected piece. -/
theorem Excursion.of_lt_sSup {x : X} {U : Set X} (hU : IsPreconnected U)
    (hx : x ∈ U) (hs : U ⊆ ball x r)
    (h : L < sSup ((fun y => dist (f y) (f x)) '' U)) :
    Excursion f x r L := by
  obtain ⟨_, ⟨y, hy, rfl⟩, hL⟩ :=
    exists_lt_of_lt_csSup (Set.Nonempty.image _ ⟨x, hx⟩) h
  exact ⟨U, hU, hx, hs, y, hy, hL.le⟩

/-- Each radius-`r` ball of a graph cover can account for at most `2*r` of the
excursion, and only if its projected center is close enough. -/
theorem Excursion.le_multiplicity {x : X} (h : Excursion f x r L) (hr : 0 < r)
    (hf : Continuous f) (hp : LipschitzWith K p) (hs : ∀ x, p (f x) = x)
    (hc : ∀ y ∈ range f, ∃ z ∈ F, dist y z ≤ r) :
    L ≤ ∑ z ∈ F, (ball (p z) ((1 + K : ℝ) * r)).indicator (fun _ => 2 * r) x := by
  classical
  obtain ⟨U, hU, hx, hsub, y, hy, hL⟩ := h
  let I (z : Y) := closedBall (dist z (f x)) r
  let A (z : Y) := x ∈ ball (p z) ((1 + K : ℝ) * r)
  let G := F.filter A
  have hcov : Icc 0 L ⊆ ⋃ z ∈ G, I z := by
    intro t ht
    obtain ⟨w, hw, rfl⟩ := hU.intermediate_value hx hy
      (hf.dist continuous_const).continuousOn
      (show t ∈ Icc (dist (f x) (f x)) (dist (f y) (f x)) from
        ⟨by simpa using ht.1, ht.2.trans hL⟩)
    obtain ⟨z, hz, hwz⟩ := hc (f w) ⟨w, rfl⟩
    have hA : A z := by
      apply mem_ball.mpr
      calc
        dist x (p z) ≤ dist x w + dist w (p z) := dist_triangle _ _ _
        _ < r + K * r := by
          apply add_lt_add_of_lt_of_le
          · rw [dist_comm]
            exact mem_ball.mp (hsub hw)
          · simpa only [hs] using (hp.dist_le_mul (f w) z).trans
              (mul_le_mul_of_nonneg_left hwz K.coe_nonneg)
        _ = (1 + K : ℝ) * r := by ring
    refine mem_iUnion₂.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hA⟩, ?_⟩
    exact mem_closedBall.mpr (by rw [Real.dist_eq]; exact (abs_dist_sub_le _ _ _).trans hwz)
  have hfin : volume (⋃ z ∈ G, I z) ≠ ∞ :=
    ((measure_biUnion_finset_le G I).trans_lt
      (ENNReal.sum_lt_top.mpr fun _ _ => measure_closedBall_lt_top)).ne
  calc
    L ≤ volume.real (Icc 0 L) := by rw [Real.volume_real_Icc, sub_zero]; exact le_max_left _ _
    _ ≤ volume.real (⋃ z ∈ G, I z) := measureReal_mono hcov hfin
    _ ≤ ∑ z ∈ G, volume.real (I z) := measureReal_biUnion_finset_le G I
    _ = ∑ _z ∈ G, 2 * r := Finset.sum_congr rfl fun _ _ => Real.volume_real_closedBall hr.le
    _ = _ := by
      unfold G
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : A z
      · rw [ite_eq_left hz, indicator_of_mem hz]
      · rw [ite_eq_right hz, indicator_of_notMem hz]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {C d : ℝ} {E : Set X}

/-- A scale-by-scale bound for every finite cover. The set of good centers
`E` can be nonmeasurable, and `μ.real E` uses its outer measure. -/
theorem cover_mass (hf : Continuous f) (hp : LipschitzWith K p) (hs : ∀ x, p (f x) = x)
    (hv : ∀ x : X, ∀ ρ : ℝ, 0 < ρ → μ.real (ball x ρ) ≤ C * ρ ^ d)
    (hr : 0 < r) (hL : 0 ≤ L) (he : ∀ x ∈ E, Excursion f x r L)
    (hc : ∀ y ∈ range f, ∃ z ∈ F, dist y z ≤ r) :
    L * μ.real E ≤ F.card * (C * ((1 + K : ℝ) * r) ^ d * (2 * r)) := by
  let R := (1 + K : ℝ) * r
  let g (z : Y) := (ball (p z) R).indicator (fun _ => 2 * r)
  have hR : 0 < R := by unfold R; positivity
  have hi : ∀ z ∈ F, Integrable (g z) μ :=
    fun z _ => (integrable_const _).indicator measurableSet_ball
  have hn : 0 ≤ᵐ[μ] fun x => ∑ z ∈ F, g z x :=
    Eventually.of_forall fun x => Finset.sum_nonneg fun z _ =>
      indicator_nonneg (fun _ _ => by positivity) x
  calc
    L * μ.real E ≤ L * μ.real {x | L ≤ ∑ z ∈ F, g z x} :=
      mul_le_mul_of_nonneg_left (measureReal_mono fun x hx =>
        (he x hx).le_multiplicity hr hf hp hs hc) hL
    _ ≤ ∫ x, ∑ z ∈ F, g z x ∂μ :=
      mul_meas_ge_le_integral_of_nonneg hn (integrable_finsetSum F hi) L
    _ = ∑ z ∈ F, ∫ x, g z x ∂μ := integral_finsetSum F hi
    _ ≤ ∑ _z ∈ F, C * R ^ d * (2 * r) := by
      refine Finset.sum_le_sum fun z _ => ?_
      unfold g
      rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hv (p z) R hR) (by positivity)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Uniform oscillation on an arbitrary positive outer measure set gives an
explicit inverse-power lower bound for every sufficiently fine cover. -/
theorem coverGrowth_of_excursions {θ : ℝ} (hf : Continuous f) (hp : LipschitzWith K p)
    (hs : ∀ x, p (f x) = x)
    (hv : ∀ x : X, ∀ ρ : ℝ, 0 < ρ → μ.real (ball x ρ) ≤ C * ρ ^ d)
    (hE : 0 < μ E) (ho : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x ∈ E, Excursion f x r (r ^ θ)) :
    CoverGrowth (range f) (d + 1 - θ) := by
  let B := |C| + 1
  have hB : 0 < B := by unfold B; positivity
  have hv' : ∀ x : X, ∀ ρ : ℝ, 0 < ρ → μ.real (ball x ρ) ≤ B * ρ ^ d :=
    fun x ρ hρ => (hv x ρ hρ).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
        (Real.rpow_nonneg hρ.le _))
  have hE' : 0 < μ.real E := ENNReal.toReal_pos hE.ne' (measure_ne_top μ E)
  refine ⟨μ.real E / (2 * B * (1 + K : ℝ) ^ d), by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ho] with r hr he
  change 0 < r at hr
  intro F hc
  have hm := cover_mass hf hp hs hv' hr (Real.rpow_nonneg hr.le θ) he hc
  apply le_of_mul_le_mul_right _ (show 0 < B * ((1 + K : ℝ) * r) ^ d * (2 * r) by positivity)
  refine le_trans (le_of_eq ?_) hm
  rw [show -(d + 1 - θ) = θ - (d + 1) by ring, Real.rpow_sub hr,
    Real.rpow_add hr, Real.rpow_one, Real.mul_rpow (by positivity) hr.le]
  field_simp

omit [MetricSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
/-- A pointwise eventual bound can be made uniform on a set of positive
outer measure. The predicate can quantify over nonmeasurable families. -/
theorem exists_uniform_radius [NeZero μ] {P : X → ℝ → Prop}
    (h : ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0, P x r) :
    ∃ E : Set X, 0 < μ E ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x ∈ E, P x r := by
  let E (n : ℕ) := {x | ∀ r ∈ Ioo 0 (1 / (n + 1 : ℝ)), P x r}
  have hcov : μ univ ≤ μ (⋃ n, E n) := by
    apply measure_mono_ae
    filter_upwards [h] with x hx _
    obtain ⟨δ, hδ, hP⟩ := (nhdsGT_basis 0).eventually_iff.mp hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    exact mem_iUnion.mpr ⟨n, fun r hr => hP ⟨hr.1, hr.2.trans hn⟩⟩
  obtain ⟨n, hn⟩ :=
    exists_measure_pos_of_not_measure_iUnion_null
      ((Measure.measure_univ_pos.mpr (NeZero.ne μ)).trans_le hcov).ne'
  refine ⟨E n, hn, (nhdsGT_basis 0).eventually_iff.mpr ⟨1 / (n + 1 : ℝ), by positivity, ?_⟩⟩
  exact fun r hr x hx => hx r hr

/-- Lower box dimension of the graph from almost sure oscillation on
connected pieces. No uniform radius over all the centers is required. -/
theorem lowerBoxDim_graph [NeZero μ] {t : ℝ} (hf : Continuous f)
    (hp : LipschitzWith K p) (hs : ∀ x, p (f x) = x)
    (hv : ∀ x : X, ∀ r : ℝ, 0 < r → μ.real (ball x r) ≤ C * r ^ d)
    (ht : t < 1)
    (ho : ∀ θ : ℝ, t < θ → θ < 1 → ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      Excursion f x r (r ^ θ)) :
    ENNReal.ofReal (d + 1 - t) ≤ lowerBoxDim (range f) := by
  have h : Tendsto (fun θ : ℝ => ENNReal.ofReal (d + 1 - θ)) (𝓝[>] t)
      (𝓝 (ENNReal.ofReal (d + 1 - t))) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id')).continuousWithinAt
  apply le_of_tendsto h
  refine (nhdsGT_basis t).eventually_iff.mpr ⟨1, ht, ?_⟩
  intro θ hθ
  obtain ⟨E, hE, hu⟩ := exists_uniform_radius (ho θ hθ.1 hθ.2)
  exact (coverGrowth_of_excursions hf hp hs hv hE hu).le_lowerBoxDim

end SmoothDynamics.GraphPacking
