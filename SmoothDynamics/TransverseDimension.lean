/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.ConditionalTower
public import SmoothDynamics.EntropyDimension
public import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Transverse tubes for successive measurable partitions

For a coarse label `a` and a finer one `b`, a tube contains all fine plaques
meeting a given ball within the coarse plaque. The key estimate `ae_tube_bound`
multiplies a fine ball bound by the coarse mass of the tube. It requires estimates
only eventually at almost every center, with no uniform threshold or holonomy
Jacobians. The factor two comes from the density theorem in the coarse plaque.

The argument is motivated by the transverse dimension estimate in D.-J. Feng,
*Dimension of invariant measures for affine iterated function systems*, and by
the tube lemma in `sascha2718/lean-fractal-geometry` (SelfAffine/FengLedrappierYoung).
Here we work directly with mathlib's conditional expectation kernels and isolate
a finite-scale estimate for arbitrary shrinking sequences.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace SmoothDynamics.TransverseDimension

open ConditionalPlaques ConditionalTower

variable {X Y Z : Type*} [MetricSpace X] [mX : MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [StandardBorelSpace X]
  [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {a : X → Y} {b : X → Z}
  {r w : ℕ → ℝ} {Γ : X → ℕ → Set X}

/-- The conditional mass is measurable even when the ball moves with its center. -/
theorem measurable_law_inter_closedBall (ha : Measurable a) {s : Set X}
    (hs : MeasurableSet s) (R : ℝ) :
    Measurable fun x => law μ a x (s ∩ closedBall x R) := by
  let K := (condExpKernel μ (mY.comap a)).comap id (measurable_id'' ha.comap_le)
  exact Kernel.measurable_kernel_prodMk_left (κ := K)
    (t := {p : X × X | p.2 ∈ s ∧ dist p.2 p.1 ≤ R})
    ((measurable_snd hs).inter (measurableSet_le
      (measurable_snd.dist measurable_fst) measurable_const))

/-- Measurability of the conditional ball mass at its center. -/
theorem measurable_law_closedBall (ha : Measurable a) (R : ℝ) :
    Measurable fun x => law μ a x (closedBall x R) := by
  simpa only [univ_inter] using
    measurable_law_inter_closedBall (μ := μ) ha MeasurableSet.univ R

variable [MeasurableEq Y] [MeasurableEq Z] [HasBesicovitchCovering X]

/-- Almost every center in a measurable set is also a conditional density point
in the weak sense needed for a sequence of radii. -/
theorem ae_density_bound (ha : Measurable a) (hr : Tendsto r atTop (𝓝[>] 0))
    {s : Set X} (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, x ∈ s → ∀ᶠ n in atTop,
      law μ a x (closedBall x (r n)) ≤ 2 * law μ a x (s ∩ closedBall x (r n)) := by
  let P (x : X) (n : ℕ) := law μ a x (closedBall x (r n)) ≤
    2 * law μ a x (s ∩ closedBall x (r n))
  let D := {x | x ∈ s → ∀ᶠ n in atTop, P x n}
  have hm : MeasurableSet D := by
    rw [show D = sᶜ ∪ ⋃ N : ℕ, ⋂ n ≥ N, {x | P x n} by
      ext x
      simp only [D, mem_union, mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_iInter,
        eventually_atTop, imp_iff_not_or]]
    exact hs.compl.union <| .iUnion fun _ => .iInter fun n => .iInter fun _ =>
      measurableSet_le (measurable_law_closedBall ha (r n))
        ((measurable_law_inter_closedBall ha hs (r n)).const_mul _)
  filter_upwards [ae_pos_on_set (μ := μ) ha.comap_le hm.compl,
    ae_same_label (μ := μ) ha] with x hx hsame
  change x ∈ D
  by_contra hx'
  apply (hx hx').ne'
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hsame, Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet
    (law μ a x) hs] with y hy hy'
  apply not_not.mpr
  intro hys
  rw [indicator_of_mem hys, Pi.one_apply] at hy'
  filter_upwards [(hy'.comp hr).eventually_const_lt ENNReal.one_half_lt_one] with n hn
  unfold P
  rw [law_eq_of_label_eq (μ := μ) hy]
  exact (ENNReal.inv_mul_le_iff two_ne_zero ENNReal.ofNat_ne_top).mp
    (ENNReal.mul_le_of_le_div hn.le)

omit [HasBesicovitchCovering X] [SecondCountableTopology X] in
/-- Bounds on a fine plaque at good centers give bounds for the coarse
conditional mass of the good part of a ball. A single conull set works for
all radii, good sets and tubes. -/
theorem ae_inter_tube_bound (ha : Measurable a) (hb : Measurable b)
    (hab : mY.comap a ≤ mZ.comap b) :
    ∀ᵐ x ∂μ, ∀ (s t : Set X) (R W : ℝ), MeasurableSet s → MeasurableSet t → 0 ≤ W →
      (∀ z ∈ s, (law μ b z).real (closedBall z (2 * R)) ≤ W) →
      (∀ y, a y = a x → ∀ z ∈ closedBall x R, b z = b y → y ∈ t) →
      (law μ a x).real (s ∩ closedBall x R) ≤ W * (law μ a x).real t := by
  have hk := (condExpKernel μ (mZ.comap b)).measurable.mono hb.comap_le le_rfl
  filter_upwards [ae_bind_condExpKernel (μ := μ) hab hb.comap_le, ae_same_label (μ := μ) ha,
    ae_ae_condExpKernel ha.comap_le (ae_same_label (μ := μ) hb)] with x hx ha' hb'
  intro s t R W hs ht hW hbound hcover
  let U := s ∩ closedBall x R
  have hu : MeasurableSet U := hs.inter measurableSet_closedBall
  have hle : law μ a x U ≤ ENNReal.ofReal W * law μ a x t := by
    calc
      law μ a x U = ∫⁻ y, law μ b y U ∂law μ a x :=
        (congrArg (fun ν : Measure X => ν U) hx.symm).trans (Measure.bind_apply hu hk.aemeasurable)
      _ ≤ ∫⁻ y, t.indicator (fun _ => ENNReal.ofReal W) y ∂law μ a x := by
        apply lintegral_mono_ae
        filter_upwards [ha', hb'] with y hay hby
        by_cases hzero : law μ b y U = 0
        · exact hzero.le.trans bot_le
        obtain ⟨z, hz, hyz⟩ : ∃ z, z ∈ U ∧ b z = b y := by
          by_contra! h
          apply hzero
          rw [measure_eq_zero_iff_ae_notMem]
          filter_upwards [hby] with z hz using fun hzu => h z hzu hz
        rw [indicator_of_mem (hcover y hay z hz.2 hyz), ← law_eq_of_label_eq (μ := μ) hyz]
        have hsub : U ⊆ closedBall z (2 * R) := by
          intro u hu'
          rw [two_mul]
          exact mem_closedBall.mpr <| (dist_triangle_right u z x).trans
            (add_le_add (mem_closedBall.mp hu'.2) (mem_closedBall.mp hz.2))
        refine (measure_mono hsub).trans ?_
        simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
          ENNReal.ofReal_le_ofReal (hbound z hz.1)
      _ = ENNReal.ofReal W * law μ a x t := by
        rw [lintegral_indicator ht, setLIntegral_const, mul_comm]
  have ht' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)) hle
  rw [ENNReal.toReal_ofReal_mul _ _ hW] at ht'
  exact ht'

/-- Multiply the fine mass bound by the transverse tube mass. The onset of
the bound is allowed to vary measurably or nonmeasurably with the center. -/
theorem ae_tube_bound (ha : Measurable a) (hb : Measurable b)
    (hab : mY.comap a ≤ mZ.comap b) (hr : Tendsto r atTop (𝓝[>] 0))
    (hw : ∀ n, 0 ≤ w n) (hΓ : ∀ x n, MeasurableSet (Γ x n))
    (hcover : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ y, a y = a x →
      ∀ z ∈ closedBall x (r n), b z = b y → y ∈ Γ x n)
    (hf : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, (law μ b x).real (closedBall x (2 * r n)) ≤ w n) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      (law μ a x).real (closedBall x (r n)) ≤ 2 * w n * (law μ a x).real (Γ x n) := by
  let S (N : ℕ) := ⋂ n ≥ N, {x | (law μ b x).real (closedBall x (2 * r n)) ≤ w n}
  have hs (N : ℕ) : MeasurableSet (S N) :=
    .iInter fun n => .iInter fun _ => measurableSet_le
      (measurable_law_closedBall hb (2 * r n)).ennreal_toReal measurable_const
  filter_upwards [hf, hcover, ae_inter_tube_bound (μ := μ) ha hb hab,
    ae_all_iff.mpr fun N => ae_density_bound (μ := μ) ha hr (hs N)] with x hx hc hi hd
  obtain ⟨N, hN⟩ := eventually_atTop.mp hx
  have hxs : x ∈ S N := mem_iInter₂.mpr hN
  filter_upwards [hc, hd N hxs, eventually_ge_atTop N] with n hn hdn hnN
  have htwo := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _)) hdn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at htwo
  rw [mul_assoc]
  exact htwo.trans <| mul_le_mul_of_nonneg_left
    (hi (S N) (Γ x n) (r n) (w n) (hs N) (hΓ x n) (hw n)
      (fun _ hz => mem_iInter₂.mp hz n hnN) hn) zero_le_two

open GrowthTransport EntropyDimension LocalDimension

variable {d c χ : ℝ}

/-- An upper bound on masses at all slightly smaller exponential rates. The
masses may vanish, which is useful when the sets are transverse tubes. -/
def LowerDecay (u : ℕ → ℝ) (d : ℝ) : Prop :=
  ∀ q < d, ∀ᶠ n : ℕ in atTop, u n ≤ Real.exp (-q * n)

/-- A prescribed mass rate implies the corresponding one-sided bound. -/
theorem lowerDecay_of_hasRate {u : ℕ → ℝ} {h : ℝ} (hu : HasRate u (-h)) :
    LowerDecay u h := by
  intro q hq
  filter_upwards [hu.1, hu.tendsto_log_div.eventually_lt_const (neg_lt_neg hq),
    eventually_gt_atTop 0] with n hp hn hn'
  exact (Real.log_le_iff_le_exp hp).mp
    ((div_lt_iff₀ (Nat.cast_pos.mpr hn')).mp hn).le

private theorem exp_rate (q : ℝ) :
    HasRate (fun n : ℕ => Real.exp (-q * n)) (-q) := by
  refine ⟨.of_forall fun n => Real.exp_pos _, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.log_exp, ← div_eq_inv_mul,
    mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne']

/-- Add the exponential decay rates of finer balls and transverse tubes.
Only a countable family of fine estimates has to hold simultaneously. -/
theorem ae_lowerDecay_add (ha : Measurable a) (hb : Measurable b)
    (hab : mY.comap a ≤ mZ.comap b) (hr : Tendsto r atTop (𝓝[>] 0))
    (hΓ : ∀ x n, MeasurableSet (Γ x n))
    (hcover : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ y, a y = a x →
      ∀ z ∈ closedBall x (r n), b z = b y → y ∈ Γ x n)
    (hf : ∀ᵐ x ∂μ, LowerDecay (fun n => (law μ b x).real (closedBall x (2 * r n))) d)
    (ht : ∀ᵐ x ∂μ, LowerDecay (fun n => (law μ a x).real (Γ x n)) c) :
    ∀ᵐ x ∂μ, LowerDecay (fun n => (law μ a x).real (closedBall x (r n))) (d + c) := by
  have hq (q : ℚ) (hq : (q : ℝ) < d) := ae_tube_bound ha hb hab hr
    (w := fun n => Real.exp (-q * (n : ℝ))) (fun _ => (Real.exp_pos _).le) hΓ hcover
    (hf.mono fun _ hx => hx _ hq)
  filter_upwards [ht, ae_all_iff.mpr fun q => ae_all_iff.mpr (hq q)] with x ht' hx
  intro p hp
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show p - c < d by linarith only [hp])
  obtain ⟨u, hu₁, hu₂⟩ := exists_between (show p - q < c by linarith only [hq₁])
  have H := ((hasRate_const (zero_lt_two : (0 : ℝ) < 2)).mul (exp_rate q)).mul (exp_rate u)
  rw [zero_add, ← neg_add] at H
  filter_upwards [hx q hq₂, ht' u hu₂, lowerDecay_of_hasRate H p
    (by linarith only [hu₁])] with n hn htn hpn
  exact hn.trans <| (mul_le_mul_of_nonneg_left htn (by positivity)).trans hpn

/-- The lower logarithmic dimension is at least `d`, with positivity recorded
separately to avoid using the artificial value of `Real.log 0`. -/
def LowerExponent (u : ℝ → ℝ) (d : ℝ) : Prop :=
  (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < u t) ∧
    ∀ q < d, ∀ᶠ t in 𝓝[>] (0 : ℝ), q ≤ Real.log (u t) / Real.log t

/-- Exact dimension gives the corresponding lower estimate. -/
theorem lowerExponent_of_hasExponent {u : ℝ → ℝ} (hu : HasExponent u d) :
    LowerExponent u d :=
  ⟨hu.1, fun _ hq => (hu.2.eventually_const_lt hq).mono fun _ h => h.le⟩

/-- Read a lower dimension estimate along a shrinking sequence. -/
theorem LowerExponent.lowerDecay {u : ℝ → ℝ} (hu : LowerExponent u d) (hχ : 0 < χ)
    (hr : HasRate r (-χ)) : LowerDecay (fun n => u (r n)) (d * χ) := by
  have ht : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr.tendsto_zero (neg_lt_zero.mpr hχ), hr.1⟩
  intro q hq
  obtain ⟨p, hp, hp'⟩ := exists_between ((div_lt_iff₀ hχ).mpr hq)
  have h := hr.tendsto_log_div.const_mul p
  rw [mul_neg] at h
  filter_upwards [ht.eventually hu.1, ht.eventually (hu.2 _ hp'),
    ht.eventually (Ioo_mem_nhdsGT zero_lt_one), eventually_gt_atTop 0,
    h.eventually_lt_const (neg_lt_neg ((div_lt_iff₀ hχ).mp hp))] with n hn hd hi hn' hlim
  apply (Real.log_le_iff_le_exp hn).mp
  rw [← mul_div_assoc] at hlim
  exact ((le_div_iff_of_neg (Real.log_neg hi.1 hi.2)).mp hd).trans
    ((div_lt_iff₀ (Nat.cast_pos.mpr hn')).mp hlim).le

/-- Interpolate the one-sided estimate to all positive radii. The sequence
of scales need not be monotone. -/
theorem lowerExponent_of_lowerDecay {u : ℝ → ℝ} (hu : Monotone u)
    (hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < u t) (hχ : 0 < χ) (hr : HasRate r (-χ))
    (hd : LowerDecay (fun n => u (r n)) d) : LowerExponent u (d / χ) := by
  obtain ⟨k, hk, hk'⟩ := exists_crossing (hr.tendsto_zero (neg_lt_zero.mpr hχ)) hr.1
  refine ⟨hp, fun q hq => ?_⟩
  obtain ⟨p, hq', hp'⟩ := exists_between ((lt_div_iff₀ hχ).mp hq)
  have he := exponent_at_times hχ (exp_rate p) hk (crossing_rate hr hk hk')
  filter_upwards [he.2.eventually_const_lt ((lt_div_iff₀ hχ).mpr hq'),
    hk.eventually (hd p hp'), hk', hp, Ioo_mem_nhdsGT zero_lt_one] with t ht hm hb hu' hi
  exact ht.le.trans <| div_le_div_of_nonpos_of_le (Real.log_neg hi.1 hi.2).le
    (Real.log_le_log hu' ((hu hb.2).trans hm))

/-- Ledrappier–Young lower estimate for two nested conditional laws. The
fine dimension bound is in space units. The transverse decay rate is per
unit time and is converted into a dimension by dividing by `χ`. -/
theorem ae_lowerExponent_add (ha : Measurable a) (hb : Measurable b)
    (hab : mY.comap a ≤ mZ.comap b) (hχ : 0 < χ) (hr : HasRate r (-χ))
    (hΓ : ∀ x n, MeasurableSet (Γ x n))
    (hcover : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ y, a y = a x →
      ∀ z ∈ closedBall x (r n), b z = b y → y ∈ Γ x n)
    (hf : ∀ᵐ x ∂μ, LowerExponent (fun t => (law μ b x).real (closedBall x t)) d)
    (ht : ∀ᵐ x ∂μ, LowerDecay (fun n => (law μ a x).real (Γ x n)) c) :
    ∀ᵐ x ∂μ, LowerExponent (fun t => (law μ a x).real (closedBall x t)) (d + c / χ) := by
  have hr' := (hasRate_const (zero_lt_two : (0 : ℝ) < 2)).mul hr
  rw [zero_add] at hr'
  have h := ae_lowerDecay_add ha hb hab
    (tendsto_nhdsWithin_iff.mpr ⟨hr.tendsto_zero (neg_lt_zero.mpr hχ), hr.1⟩)
    hΓ hcover (hf.mono fun _ h => h.lowerDecay hχ hr') ht
  filter_upwards [h, ae_mem_support (μ := μ) ha.comap_le] with x hx hs
  rw [show d + c / χ = (d * χ + c) / χ by rw [add_div, mul_div_cancel_right₀ _ hχ.ne']]
  apply lowerExponent_of_lowerDecay
    (fun _ _ h => measureReal_mono (closedBall_subset_closedBall h)) _ hχ hr hx
  filter_upwards [self_mem_nhdsWithin] with t (ht' : 0 < t)
  exact ENNReal.toReal_pos
    ((Measure.mem_support_iff_forall x).mp hs _ (closedBall_mem_nhds x ht')).ne'
    (measure_ne_top _ _)

/-- A locally Hölder coordinate transverse to the fine plaques contributes
its projected lower dimension times the Hölder exponent. Uniform estimates
across different coarse atoms are unnecessary. -/
theorem ae_lowerExponent_of_holder_projection {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {π : X → X → E} {C : X → ℝ} {α : ℝ}
    (ha : Measurable a) (hb : Measurable b) (hab : mY.comap a ≤ mZ.comap b)
    (hπ : ∀ x, Measurable (π x))
    (hconst : ∀ᵐ x ∂μ, ∀ y, a y = a x → ∀ z, b z = b y → π x z = π x y)
    (hα : 0 < α) (hlip : ∀ᵐ x ∂μ, 0 < C x ∧ ∃ ε > 0, ∀ z, a z = a x → dist z x < ε →
      dist (π x z) (π x x) ≤ C x * dist z x ^ α)
    (hf : ∀ᵐ x ∂μ, LowerExponent (fun t => (law μ b x).real (closedBall x t)) d)
    (hp : ∀ᵐ x ∂μ, LowerExponent (fun t =>
      ((law μ a x).map (π x)).real (closedBall (π x x) t)) c) :
    ∀ᵐ x ∂μ, LowerExponent (fun t => (law μ a x).real (closedBall x t)) (d + c * α) := by
  let r (n : ℕ) := Real.exp (-1 * n)
  have hr : HasRate r (-1) := exp_rate 1
  have hrα : HasRate (fun n => r n ^ α) (-α) := by
    have he (n : ℕ) : r n ^ α = Real.exp (-α * n) := by
      unfold r
      rw [← Real.exp_mul]
      congr 1
      ring
    simp_rw [he]
    exact exp_rate α
  let Γ (x : X) (n : ℕ) := π x ⁻¹' closedBall (π x x) (C x * r n ^ α)
  have hcover : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ y, a y = a x →
      ∀ z ∈ closedBall x (r n), b z = b y → y ∈ Γ x n := by
    have hfact := (measurable_iff_comap_le.mpr hab).factorsThrough
    filter_upwards [hconst, hlip] with x hx hx'
    obtain ⟨hc, ε, hε, hl⟩ := hx'
    filter_upwards [(hr.tendsto_zero (by norm_num)).eventually_lt_const hε] with n hn
    intro y hy z hz hz'
    have hd := mem_closedBall.mp hz
    apply mem_closedBall.mpr
    rw [← hx y hy z hz']
    exact (hl z ((hfact hz').trans hy) (hd.trans_lt hn)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd hα.le) hc.le)
  have ht : ∀ᵐ x ∂μ, LowerDecay (fun n => (law μ a x).real (Γ x n)) (c * α) := by
    filter_upwards [hlip, hp] with x hx hx'
    have h := (hasRate_const hx.1).mul hrα
    rw [zero_add] at h
    have hc := hx'.lowerDecay hα h
    simpa only [measureReal_def, Measure.map_apply (hπ x) measurableSet_closedBall, Γ]
      using hc
  simpa only [div_one] using ae_lowerExponent_add ha hb hab zero_lt_one hr
    (fun x _ => hπ x measurableSet_closedBall) hcover hf ht

/-- A Lipschitz transverse coordinate allows us to add the fine dimension
and the projected dimension. Both the coordinate and its local Lipschitz
constant may depend on the center. Only the restriction of the coordinate
to a single coarse atom must be constant along its fine plaques. -/
theorem ae_lowerExponent_of_projection {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {π : X → X → E} {C : X → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hab : mY.comap a ≤ mZ.comap b)
    (hπ : ∀ x, Measurable (π x))
    (hconst : ∀ᵐ x ∂μ, ∀ y, a y = a x → ∀ z, b z = b y → π x z = π x y)
    (hlip : ∀ᵐ x ∂μ, 0 < C x ∧ ∃ ε > 0, ∀ z, a z = a x → dist z x < ε →
      dist (π x z) (π x x) ≤ C x * dist z x)
    (hf : ∀ᵐ x ∂μ, LowerExponent (fun t => (law μ b x).real (closedBall x t)) d)
    (hp : ∀ᵐ x ∂μ, LowerExponent (fun t =>
      ((law μ a x).map (π x)).real (closedBall (π x x) t)) c) :
    ∀ᵐ x ∂μ, LowerExponent (fun t => (law μ a x).real (closedBall x t)) (d + c) := by
  have h : ∀ᵐ x ∂μ, 0 < C x ∧ ∃ ε > 0, ∀ z, a z = a x → dist z x < ε →
      dist (π x z) (π x x) ≤ C x * dist z x ^ (1 : ℝ) := by
    simpa only [Real.rpow_one] using hlip
  simpa only [mul_one] using
    ae_lowerExponent_of_holder_projection ha hb hab hπ hconst zero_lt_one h hf hp

end SmoothDynamics.TransverseDimension
