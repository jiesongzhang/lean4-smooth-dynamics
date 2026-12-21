/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Iterate
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Ring

/-!
# Fast sets defined by backward exponential contraction

For an invertible map and a cutoff `τ`, the fast set consists of points whose backward
orbits approach the center with upper logarithmic rate strictly less than `-τ`.
The metric definition makes sense at every center, without assuming Pesin regularity.

* `mem_iff_exp_bound` converts the extended-real limsup into a real exponential estimate.
* `mapsTo_of_semiconj` projects fast sets under Lipschitz factors.
* `projected_chart_bound` controls the loss of rate in time-dependent local charts.
* `image_leaf` and `leaf_eq` give equivariance and independence of the chosen center.
* `eventually_dist_lt` allows radii that shrink exponentially along the backward orbit.
* `exists_closed_cover` and `measurableSet_relation` describe the relation on pairs of points.

These results concern ambient distances. Identifying the fast sets with immersed
manifolds, and estimating distances in their intrinsic metrics, require further input.
-/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace SmoothDynamics.FastLeaves

noncomputable section

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The normalized logarithmic distance with the convention `log 0 = -∞`.
The value assigned at time zero does not affect any tail estimate. -/
def logRate (n : ℕ) (x y : X) : EReal :=
  if dist x y = 0 then ⊥ else ((Real.log (dist x y) / n : ℝ) : EReal)

theorem logRate_lt_iff {n : ℕ} (hn : 0 < n) {x y : X} {s : ℝ} :
    logRate n x y < (s : EReal) ↔ dist x y < Real.exp (s * n) := by
  unfold logRate
  by_cases h : dist x y = 0
  · rw [ite_eq_left h, h]
    exact iff_of_true (EReal.bot_lt_coe _) (Real.exp_pos _)
  · rw [ite_eq_right h, EReal.coe_lt_coe_iff, div_lt_iff₀ (Nat.cast_pos.mpr hn),
      Real.log_lt_iff_lt_exp (lt_of_le_of_ne dist_nonneg (Ne.symm h))]

/-- Fast set at a strict cutoff on the backward contraction rate. -/
def leaf (T : X ≃ X) (τ : ℝ) (x : X) : Set X :=
  {y | limsup (fun n : ℕ => logRate n (T.symm^[n] x) (T.symm^[n] y)) atTop <
    ((-τ : ℝ) : EReal)}

variable {T : X ≃ X} {S : Y ≃ Y} {τ σ : ℝ} {x y z : X}

/-- The slack in the strict cutoff absorbs arbitrary constant factors. -/
theorem mem_iff_exp_bound :
    y ∈ leaf T τ x ↔ ∃ r : ℝ, τ < r ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n : ℕ in atTop, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * Real.exp (-r * n) := by
  unfold leaf
  rw [Set.mem_ofPred_eq]
  constructor
  · intro h
    obtain ⟨s, hs, ht⟩ := EReal.exists_between_coe_real h
    refine ⟨-s, lt_neg.mpr (EReal.coe_lt_coe_iff.mp ht), 1, zero_le_one, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hs, eventually_gt_atTop 0] with n hn hpos
    rw [one_mul, neg_neg]
    exact ((logRate_lt_iff hpos).mp hn).le
  · rintro ⟨r, hr, C, _, h⟩
    obtain ⟨s, hs, hsr⟩ := exists_between hr
    have hdiv : Tendsto (fun n : ℕ => Real.exp ((r - s) * n)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hsr))
    refine lt_of_le_of_lt (limsup_le_of_le (h := ?_)) (EReal.coe_lt_coe (neg_lt_neg hs))
    filter_upwards [h, hdiv.eventually (eventually_gt_atTop C), eventually_gt_atTop 0]
      with n hn hc hnpos
    apply le_of_lt
    rw [logRate_lt_iff hnpos]
    calc
      _ ≤ C * Real.exp (-r * n) := hn
      _ < Real.exp ((r - s) * n) * Real.exp (-r * n) :=
        mul_lt_mul_of_pos_right hc (Real.exp_pos _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Raising the cutoff can only shrink the fast sets. -/
theorem leaf_antitone (h : σ ≤ τ) : leaf T τ x ⊆ leaf T σ x := by
  intro y hy
  exact lt_of_lt_of_le hy (EReal.coe_le_coe (neg_le_neg h))

@[simp] theorem mem_self (T : X ≃ X) (τ : ℝ) (x : X) : x ∈ leaf T τ x := by
  refine mem_iff_exp_bound.mpr ⟨τ + 1, lt_add_one _, 0, le_rfl, ?_⟩
  exact Eventually.of_forall fun _ => by simp

theorem mem_symm (h : y ∈ leaf T τ x) : x ∈ leaf T τ y := by
  obtain ⟨r, hr, C, hC, hd⟩ := mem_iff_exp_bound.mp h
  refine mem_iff_exp_bound.mpr ⟨r, hr, C, hC, hd.mono ?_⟩
  intro n hn
  rw [dist_comm]
  exact hn

theorem mem_trans (hxy : y ∈ leaf T τ x) (hyz : z ∈ leaf T τ y) : z ∈ leaf T τ x := by
  obtain ⟨r, hr, A, hA, ha⟩ := mem_iff_exp_bound.mp hxy
  obtain ⟨s, hs, B, hB, hb⟩ := mem_iff_exp_bound.mp hyz
  refine mem_iff_exp_bound.mpr ⟨min r s, lt_min hr hs, A + B, add_nonneg hA hB, ?_⟩
  filter_upwards [ha, hb] with n hn hm
  have hmono : ∀ u : ℝ, min r s ≤ u → Real.exp (-u * n) ≤ Real.exp (-(min r s) * n) :=
    fun _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _))
  rw [add_mul]
  exact (dist_triangle _ (T.symm^[n] y) _).trans <| add_le_add
    (hn.trans (mul_le_mul_of_nonneg_left (hmono _ (min_le_left _ _)) hA))
    (hm.trans (mul_le_mul_of_nonneg_left (hmono _ (min_le_right _ _)) hB))

/-- All points of a fast set have the same fast set. -/
theorem leaf_eq (h : y ∈ leaf T τ x) : leaf T τ y = leaf T τ x :=
  Set.Subset.antisymm (fun _ => mem_trans h) (fun _ => mem_trans (mem_symm h))

omit [PseudoMetricSpace X] [PseudoMetricSpace Y] in
private theorem backward_semiconj {p : X → Y} (hp : Function.Semiconj p T S) :
    Function.Semiconj p T.symm S.symm := by
  intro z
  apply S.injective
  rw [← hp, T.apply_symm_apply, S.apply_symm_apply]

/-- A Lipschitz factor of an invertible system maps each fast set into
the corresponding fast set at the same cutoff. No inverse Lipschitz bound is needed. -/
theorem mapsTo_of_semiconj {p : X → Y} {K : ℝ≥0}
    (hp : Function.Semiconj p T S) (hK : LipschitzWith K p) :
    Set.MapsTo p (leaf T τ x) (leaf S τ (p x)) := by
  have hback := backward_semiconj hp
  intro y hy
  obtain ⟨r, hr, C, hC, hd⟩ := mem_iff_exp_bound.mp hy
  refine mem_iff_exp_bound.mpr ⟨r, hr, K * C, mul_nonneg K.coe_nonneg hC, hd.mono ?_⟩
  intro n hn
  rw [← hback.iterate_right n x, ← hback.iterate_right n y, mul_assoc]
  exact hK.dist_le_mul_of_le hn

/-- Quantitative projection in time-dependent coordinates.

At time `n`, suppose the base chart domain `U n` contains the ambient ball of radius
`R exp(-ε n)`, and the chart distance from its center `δ n` costs at most `B exp(ε n)`
times the ambient distance there. If the upstairs orbit contracts at rate `λ - ε`
and the initial bound is sufficiently small, the projected orbit stays in every chart
and contracts in those coordinates at rate `λ - 2 ε`. -/
theorem projected_chart_bound {p : X → Y} {K : ℝ≥0}
    (hp : Function.Semiconj p T S) (hK : LipschitzWith K p)
    {lam ε R r B : ℝ} (hgap : 0 ≤ lam - 2 * ε) (hB : 0 ≤ B)
    (hr : 0 ≤ r) (hsmall : K * r ≤ R) {U : ℕ → Set Y} {δ : ℕ → Y → ℝ}
    (hchart : ∀ n : ℕ, ∀ v : Y, dist (S.symm^[n] (p x)) v ≤ R * Real.exp (-ε * n) →
      v ∈ U n ∧ δ n v ≤ B * Real.exp (ε * n) * dist (S.symm^[n] (p x)) v)
    (hd : ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ r * Real.exp (-(lam - ε) * n))
    (n : ℕ) :
    S.symm^[n] (p y) ∈ U n ∧
      δ n (S.symm^[n] (p y)) ≤ B * (K * r) * Real.exp (-(lam - 2 * ε) * n) := by
  have hback := backward_semiconj hp
  have he : dist (S.symm^[n] (p x)) (S.symm^[n] (p y)) ≤
      K * r * Real.exp (-(lam - ε) * n) := by
    rw [← hback.iterate_right n x, ← hback.iterate_right n y, mul_assoc]
    exact hK.dist_le_mul_of_le (hd n)
  have hs : -(lam - ε) ≤ -ε := by
    rw [neg_le_neg_iff, le_sub_iff_add_le, ← two_mul]
    exact sub_nonneg.mp hgap
  have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n))
  obtain ⟨hu, hδ⟩ := hchart n _ (he.trans (mul_le_mul hsmall hm
    (Real.exp_pos _).le ((mul_nonneg K.coe_nonneg hr).trans hsmall)))
  refine ⟨hu, hδ.trans ?_⟩
  calc
    _ ≤ B * Real.exp (ε * n) * (K * r * Real.exp (-(lam - ε) * n)) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg hB (Real.exp_pos _).le)
    _ = _ := by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring

/-- Shifting both orbits by one backward step preserves the strict rate. -/
theorem mem_symm_apply_iff : T.symm y ∈ leaf T τ (T.symm x) ↔ y ∈ leaf T τ x := by
  rw [mem_iff_exp_bound, mem_iff_exp_bound]
  constructor
  · rintro ⟨r, hr, C, hC, hd⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hd
    refine ⟨r, hr, C * Real.exp r, mul_nonneg hC (Real.exp_pos _).le,
      eventually_atTop.mpr ⟨N + 1, ?_⟩⟩
    rintro (_ | n) hn
    · exact (Nat.not_succ_le_zero _ hn).elim
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Nat.cast_succ, mul_assoc,
      ← Real.exp_add, show r + -r * ((n : ℝ) + 1) = -r * n by ring]
    exact hN n (Nat.le_of_succ_le_succ hn)
  · rintro ⟨r, hr, C, hC, hd⟩
    refine ⟨r, hr, C * Real.exp (-r), mul_nonneg hC (Real.exp_pos _).le, ?_⟩
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hd] with n hn
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Nat.cast_succ,
      show -r * ((n : ℝ) + 1) = -r + -r * n by ring, Real.exp_add, ← mul_assoc] at hn
    exact hn

theorem mem_apply_iff : T y ∈ leaf T τ (T x) ↔ y ∈ leaf T τ x := by
  simpa only [Equiv.symm_apply_apply] using
    (mem_symm_apply_iff (T := T) (τ := τ) (x := T x) (y := T y)).symm

/-- Equivariance of the entire fast sets, with no Lipschitz assumption on the dynamics. -/
theorem image_leaf (T : X ≃ X) (τ : ℝ) (x : X) : T '' leaf T τ x = leaf T τ (T x) := by
  ext y
  obtain ⟨z, rfl⟩ := T.surjective y
  rw [mem_apply_iff]
  constructor
  · rintro ⟨w, hw, he⟩
    exact T.injective he ▸ hw
  · exact fun h => ⟨z, h, rfl⟩

/-- The exponential margin gives convergence even after weighting with the cutoff rate. -/
theorem weighted_dist_tendsto_zero (h : y ∈ leaf T τ x) :
    Tendsto (fun n : ℕ => Real.exp (τ * n) * dist (T.symm^[n] x) (T.symm^[n] y))
      atTop (𝓝 0) := by
  obtain ⟨r, hr, C, _, hd⟩ := mem_iff_exp_bound.mp h
  have hdecay : Tendsto (fun n : ℕ => Real.exp (-((r - τ) * n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hr))
  have hlim : Tendsto (fun n : ℕ => C * Real.exp (-((r - τ) * n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdecay.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le dist_nonneg)
    ?_ hlim
  filter_upwards [hd] with n hn
  calc
    _ ≤ Real.exp (τ * n) * (C * Real.exp (-r * n)) :=
      mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
    _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- Backward orbits on a fast set with nonnegative cutoff are asymptotic. -/
theorem dist_tendsto_zero (h : y ∈ leaf T τ x) (hτ : 0 ≤ τ) :
    Tendsto (fun n : ℕ => dist (T.symm^[n] x) (T.symm^[n] y)) atTop (𝓝 0) := by
  simpa only [zero_mul, Real.exp_zero, one_mul] using
    weighted_dist_tendsto_zero (leaf_antitone hτ h)

/-- Every point eventually enters any sequence of ambient balls whose radii
are bounded below by a positive multiple of `exp (-τ * n)` along the backward orbit. -/
theorem eventually_dist_lt (h : y ∈ leaf T τ x) {R : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hR : ∀ᶠ n : ℕ in atTop, a * Real.exp (-τ * n) ≤ R n) :
    ∀ᶠ n : ℕ in atTop, dist (T.symm^[n] x) (T.symm^[n] y) < R n := by
  filter_upwards [(weighted_dist_tendsto_zero h).eventually_lt_const ha, hR] with n hn hr
  apply lt_of_lt_of_le _ hr
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hn

/-- The fast relation is an Fσ subset of the product whenever the inverse dynamics
are continuous. Each closed piece fixes a rational decay rate and a tail start. -/
theorem exists_closed_cover (T : X ≃ X) (τ : ℝ) (hT : Continuous T.symm) :
    ∃ A : {q : ℚ // τ < (q : ℝ)} → ℕ → Set (X × X),
      (∀ q N, IsClosed (A q N)) ∧ {p : X × X | p.2 ∈ leaf T τ p.1} = ⋃ q, ⋃ N, A q N := by
  let A (q : {q : ℚ // τ < (q : ℝ)}) (N : ℕ) :=
    ⋂ n : ℕ, ⋂ (_ : N ≤ n), {p : X × X |
      dist (T.symm^[n] p.1) (T.symm^[n] p.2) ≤ Real.exp (-(q.val : ℝ) * n)}
  refine ⟨A, fun _ _ => isClosed_iInter fun n => isClosed_iInter fun _ => ?_, ?_⟩
  · exact isClosed_le (((hT.iterate n).comp continuous_fst).dist
      ((hT.iterate n).comp continuous_snd)) continuous_const
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A, Set.mem_iInter]
  constructor
  · intro h
    obtain ⟨r, hr, C, hC, hd⟩ := mem_iff_exp_bound.mp h
    obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hr
    have hq' : p.2 ∈ leaf T q p.1 := mem_iff_exp_bound.mpr ⟨r, hqr, C, hC, hd⟩
    have hlt := eventually_dist_lt hq' zero_lt_one
      (R := fun n => Real.exp (-(q : ℝ) * n)) (Eventually.of_forall fun _ => by simp)
    exact ⟨⟨q, hq⟩, eventually_atTop.mp (hlt.mono fun _ hn => hn.le)⟩
  · rintro ⟨q, N, h⟩
    refine mem_iff_exp_bound.mpr ⟨q.val, q.property, 1, zero_le_one, ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [one_mul]
    exact h n hn

/-- Borel measurability of fast membership jointly in the center and the test point. -/
theorem measurableSet_relation [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] (T : X ≃ X) (τ : ℝ) (hT : Continuous T.symm) :
    MeasurableSet {p : X × X | p.2 ∈ leaf T τ p.1} := by
  obtain ⟨A, hA, he⟩ := exists_closed_cover T τ hT
  rw [he]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun n => (hA q n).measurableSet

end

end SmoothDynamics.FastLeaves
