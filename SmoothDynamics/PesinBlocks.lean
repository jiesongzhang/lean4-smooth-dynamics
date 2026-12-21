/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Slowly varying bounds and recurrent blocks

For a real log cost `c` and tolerance `ε`, the two-sided envelope is the supremum of
`c (T^n x) - ε |n|` over all integer times. It is finite at each point where the cost
grows sublinearly in both directions. Its variation along orbits controls the loss of
chart size. The two limits in `regular_of_sublinear` have the form of the conclusion
of `ErgodicTheory.ae_tendsto_orbit_div_atTop_zero` applied in both time directions.

The measurable block arguments also apply to local radii unrelated to the log cost.
They extract uniform estimates within any prescribed measurable set, allowing
arbitrarily small loss of measure. Constructing local charts is a separate problem.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SmoothDynamics.PesinBlocks

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
  {c : X → ℝ} {ε : ℝ} {x : X}

/-- Integer time along the orbit of an invertible measurable map. -/
def orbit (T : X ≃ᵐ X) (k : ℤ) : X → X := ⇑((T.toEquiv : Equiv.Perm X) ^ k)

theorem orbit_natCast (T : X ≃ᵐ X) (n : ℕ) : orbit T n = T^[n] := by
  rw [orbit, zpow_natCast, Equiv.Perm.coe_pow]
  rfl

theorem orbit_neg_natCast (T : X ≃ᵐ X) (n : ℕ) : orbit T (-n) = T.symm^[n] := by
  rw [orbit, zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow]
  rfl

theorem orbit_add (T : X ≃ᵐ X) (k l : ℤ) (x : X) :
    orbit T (k + l) x = orbit T k (orbit T l x) := by
  rw [orbit, zpow_add, Equiv.Perm.mul_apply]
  rfl

theorem measurable_orbit (T : X ≃ᵐ X) (k : ℤ) : Measurable (orbit T k) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [orbit_natCast]
    exact T.measurable.iterate n
  · rw [orbit_neg_natCast]
    exact T.symm.measurable.iterate n

/-- Boundedness needed to interpret the real supremum defining `envelope`. -/
def Regular (T : X ≃ᵐ X) (c : X → ℝ) (ε : ℝ) (x : X) : Prop :=
  BddAbove (range fun k : ℤ => c (orbit T k x) - ε * |(k : ℝ)|)

/-- The smallest upper intercept for the bounds with slope `ε` at a regular center. -/
def envelope (T : X ≃ᵐ X) (c : X → ℝ) (ε : ℝ) (x : X) : ℝ :=
  ⨆ k : ℤ, c (orbit T k x) - ε * |(k : ℝ)|

theorem measurableSet_regular (T : X ≃ᵐ X) (hc : Measurable c) (ε : ℝ) :
    MeasurableSet {x | Regular T c ε x} :=
  measurableSet_bddAbove_range fun k => (hc.comp (measurable_orbit T k)).sub measurable_const

theorem measurable_envelope (T : X ≃ᵐ X) (hc : Measurable c) (ε : ℝ) :
    Measurable (envelope T c ε) :=
  Measurable.iSup fun k => (hc.comp (measurable_orbit T k)).sub measurable_const

private theorem bddAbove_of_sublinear {a : ℕ → ℝ} (hε : 0 < ε)
    (ha : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * a n) atTop (𝓝 0)) :
    BddAbove (range fun n : ℕ => a n - ε * n) := by
  apply IsBoundedUnder.bddAbove_range
  refine ⟨0, eventually_map.mpr ?_⟩
  filter_upwards [ha.eventually_lt_const hε, eventually_gt_atTop 0] with n hn hn'
  rw [← div_eq_inv_mul, div_lt_iff₀ (Nat.cast_pos.mpr hn')] at hn
  exact sub_nonpos.mpr hn.le

/-- Sublinear growth in both directions suffices for each positive tolerance. -/
theorem regular_of_sublinear (hε : 0 < ε)
    (hf : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * c (T^[n] x)) atTop (𝓝 0))
    (hb : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * c (T.symm^[n] x)) atTop (𝓝 0)) :
    Regular T c ε x := by
  obtain ⟨A, hA⟩ := bddAbove_of_sublinear hε hf
  obtain ⟨B, hB⟩ := bddAbove_of_sublinear hε hb
  refine ⟨max A B, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [orbit_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact le_max_of_le_left (hA (mem_range_self n))
  · rw [orbit_neg_natCast, Int.cast_neg, abs_neg, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact le_max_of_le_right (hB (mem_range_self n))

theorem Regular.cost_le (h : Regular T c ε x) (k : ℤ) :
    c (orbit T k x) ≤ envelope T c ε x + ε * |(k : ℝ)| :=
  sub_le_iff_le_add.mp (le_ciSup h k)

theorem Regular.le_envelope (h : Regular T c ε x) : c x ≤ envelope T c ε x := by
  simpa only [orbit, zpow_zero, Equiv.Perm.coe_one, id_eq, Int.cast_zero, abs_zero, mul_zero,
    add_zero] using h.cost_le 0

private theorem Regular.shift_bound (h : Regular T c ε x) (hε : 0 ≤ ε) (k l : ℤ) :
    c (orbit T l (orbit T k x)) - ε * |(l : ℝ)| ≤ envelope T c ε x + ε * |(k : ℝ)| := by
  rw [← orbit_add, sub_le_iff_le_add, add_assoc, ← mul_add]
  refine (h.cost_le _).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hε) _)
  rw [Int.cast_add, add_comm (l : ℝ)]
  exact abs_add_le _ _

theorem Regular.shift (h : Regular T c ε x) (hε : 0 ≤ ε) (k : ℤ) :
    Regular T c ε (orbit T k x) :=
  ⟨envelope T c ε x + ε * |(k : ℝ)|, forall_mem_range.mpr (h.shift_bound hε k)⟩

/-- Slow variation of the logarithmic majorant holds at all integer times. -/
theorem Regular.slow (h : Regular T c ε x) (hε : 0 ≤ ε) (k : ℤ) :
    |envelope T c ε (orbit T k x) - envelope T c ε x| ≤ ε * |(k : ℝ)| := by
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (ciSup_le (h.shift_bound hε k)), ?_⟩
  have hr : envelope T c ε (orbit T (-k) (orbit T k x)) ≤
      envelope T c ε (orbit T k x) + ε * |((-k : ℤ) : ℝ)| :=
    ciSup_le ((h.shift hε k).shift_bound hε (-k))
  rw [← orbit_add, neg_add_cancel, Int.cast_neg, abs_neg, orbit, zpow_zero,
    Equiv.Perm.coe_one, id_eq] at hr
  exact sub_le_iff_le_add'.mpr hr

/-- A strictly positive radius at every center. At regular points it is at most
`exp (-c x)` and varies slowly along orbits. -/
def radius (T : X ≃ᵐ X) (c : X → ℝ) (ε : ℝ) (x : X) : ℝ :=
  Real.exp (-envelope T c ε x)

theorem measurable_radius (T : X ≃ᵐ X) (hc : Measurable c) (ε : ℝ) :
    Measurable (radius T c ε) :=
  Real.continuous_exp.measurable.comp (measurable_envelope T hc ε).neg

theorem radius_pos (T : X ≃ᵐ X) (c : X → ℝ) (ε : ℝ) (x : X) :
    0 < radius T c ε x := Real.exp_pos _

theorem Regular.radius_le (h : Regular T c ε x) : radius T c ε x ≤ Real.exp (-c x) :=
  Real.exp_le_exp.mpr (neg_le_neg h.le_envelope)

/-- Two-sided exponential comparison of the regularized chart radii. -/
theorem Regular.radius_bounds (h : Regular T c ε x) (hε : 0 ≤ ε) (k : ℤ) :
    radius T c ε x * Real.exp (-ε * |(k : ℝ)|) ≤ radius T c ε (orbit T k x) ∧
    radius T c ε (orbit T k x) ≤ radius T c ε x * Real.exp (ε * |(k : ℝ)|) := by
  obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.mp (h.slow hε k)
  simp only [radius, ← Real.exp_add, Real.exp_le_exp, neg_mul]
  constructor
  · rw [← neg_add, neg_le_neg_iff]
    exact sub_le_iff_le_add'.mp h₁
  · rw [le_neg_add_iff_add_le, ← sub_eq_add_neg]
    exact h₂

variable {S : Set X} {a : ℝ≥0∞} {ρ : X → ℝ≥0∞}

/-- Given any target strictly below the mass of `S`, find a measurable subset
above that target with a common upper bound for the cost and a positive lower
bound for the radius. Several radii can be combined by taking their minimum. -/
theorem exists_uniform_block (hS : MeasurableSet S) (ha : a < μ S) (hc : Measurable c)
    (hρ : Measurable ρ) (hpos : ∀ᵐ x ∂μ, x ∈ S → 0 < ρ x) :
    ∃ B : Set X, MeasurableSet B ∧ B ⊆ S ∧ a < μ B ∧
      ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ≥0∞, 0 < r ∧ r < ∞ ∧ ∀ x ∈ B, c x ≤ C ∧ r ≤ ρ x := by
  let G (n : ℕ) := S ∩ {x | c x ≤ (n : ℝ)} ∩ {x | (n : ℝ≥0∞)⁻¹ ≤ ρ x}
  have hmono : Monotone G := by
    intro i j hij x hx
    exact ⟨⟨hx.1.1, (show c x ≤ (i : ℝ) from hx.1.2).trans (Nat.cast_le.mpr hij)⟩,
      (ENNReal.inv_le_inv' (show (i : ℝ≥0∞) ≤ j from Nat.cast_le.mpr hij)).trans hx.2⟩
  have hmass : μ S ≤ μ (⋃ n, G n) := by
    apply measure_mono_ae
    filter_upwards [hpos] with x hx hxs
    obtain ⟨i, hi⟩ := exists_nat_gt (c x)
    obtain ⟨j, hj⟩ := ENNReal.exists_inv_nat_lt (hx hxs).ne'
    exact mem_iUnion.mpr ⟨max i j,
      ⟨hxs, hi.le.trans (Nat.cast_le.mpr (le_max_left _ _))⟩,
      (ENNReal.inv_le_inv' (Nat.cast_le.mpr (le_max_right _ _))).trans hj.le⟩
  obtain ⟨n, hn, hn'⟩ := (((tendsto_measure_iUnion_atTop hmono).eventually_const_lt
    (ha.trans_le hmass)).and (eventually_gt_atTop 0)).exists
  exact ⟨G n, (hS.inter (measurableSet_le hc measurable_const)).inter
    (measurableSet_le measurable_const hρ), fun _ hx => hx.1.1, hn, n, Nat.cast_pos.mpr hn',
    (n : ℝ≥0∞)⁻¹, ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _),
    ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr hn'), fun _ hx => ⟨hx.1.2, hx.2⟩⟩

/-- Ergodicity promotes Poincaré recurrence inside a positive-measure block to
infinitely many visits from almost every point of the ambient space. -/
theorem ae_frequent_visits [IsFiniteMeasure μ] {f : X → X} (hf : Ergodic f μ)
    (hS : MeasurableSet S) (hpos : 0 < μ S) :
    ∀ᵐ x ∂μ, ∃ᶠ n : ℕ in atTop, f^[n] x ∈ S := by
  let A := {x | ∃ᶠ n : ℕ in atTop, f^[n] x ∈ S}
  have hA : MeasurableSet A := by
    simp only [A, frequently_atTop, ofPred_forall, ofPred_exists, ofPred_and]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun n =>
      (measurableSet_setOfPred.mpr measurable_const).inter (hS.preimage (hf.measurable.iterate n))
  have hinv : f ⁻¹' A =ᵐ[μ] A := by
    refine ae_of_all _ fun x => ?_
    change (∃ᶠ n : ℕ in atTop, f^[n] (f x) ∈ S) ↔ ∃ᶠ n : ℕ in atTop, f^[n] x ∈ S
    conv_rhs => rw [← map_add_atTop_eq_nat 1, frequently_map]
    rfl
  rcases hf.ae_mem_or_ae_notMem hA.nullMeasurableSet hinv with h | h
  · exact h
  · have hr := hf.toMeasurePreserving.conservative.ae_mem_imp_frequently_image_mem
      hS.nullMeasurableSet
    exact (hpos.ne' (measure_eq_zero_iff_ae_notMem.mpr ((hr.and h).mono
      fun _ hx hs => hx.2 (hx.1 hs)))).elim

/-- A recurrent block of prescribed minimum mass. The radius is bounded below
on the block, while the cost estimate holds for *all* integer times along
orbits starting on the block. Almost every point in the ambient space visits
the block infinitely often in both time directions. -/
theorem exists_recurrent_block [IsFiniteMeasure μ] (hT : Ergodic T μ)
    (hS : MeasurableSet S) (ha : a < μ S) (hc : Measurable c) (hρ : Measurable ρ)
    (hpos : ∀ᵐ x ∂μ, x ∈ S → 0 < ρ x) (hreg : ∀ᵐ x ∂μ, Regular T c ε x) :
    ∃ B : Set X, MeasurableSet B ∧ B ⊆ S ∧ a < μ B ∧
      (∀ᵐ x ∂μ, (∃ᶠ n : ℕ in atTop, T^[n] x ∈ B) ∧
        (∃ᶠ n : ℕ in atTop, T.symm^[n] x ∈ B)) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ≥0∞, 0 < r ∧ r < ∞ ∧
        ∀ x ∈ B, r ≤ ρ x ∧ ∀ k : ℤ, c (orbit T k x) ≤ C + ε * |(k : ℝ)| := by
  have hmass : a < μ (S ∩ {x | Regular T c ε x}) := by
    refine ha.trans_le (measure_mono_ae ?_)
    filter_upwards [hreg] with x hx hxs using ⟨hxs, hx⟩
  obtain ⟨B, hB, hsub, hm, C, hC, r, hr, hr', hest⟩ :=
    exists_uniform_block (hS.inter (measurableSet_regular T hc ε)) hmass
      (measurable_envelope T hc ε) hρ (hpos.mono fun _ hx hs => hx hs.1)
  have hp := bot_le.trans_lt hm
  refine ⟨B, hB, fun _ hx => (hsub hx).1, hm, (ae_frequent_visits hT hB hp).and
    (ae_frequent_visits (Ergodic.symm hT) hB hp), C, hC, r, hr, hr', ?_⟩
  intro x hx
  have h : Regular T c ε x := (hsub hx).2
  exact ⟨(hest x hx).2, fun k => (h.cost_le k).trans (add_le_add_left (hest x hx).1 _)⟩

end

end SmoothDynamics.PesinBlocks
