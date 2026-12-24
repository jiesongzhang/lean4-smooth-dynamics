module

public import PesinBridge.TubeMeasurable
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ball bounds for measures obtained by sweeping a family of fast plaques

A Lipschitz coordinate bounds the size of the parameters that can hit a ball.
The other factor counts the centers whose tubes meet the ball. We use a
single product rectangle, so the set of centers need not be measurable.
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped NNReal

namespace InvariantGraphs

variable {X U : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace U] [MeasurableSpace U] [BorelSpace U]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure U} [IsFiniteMeasure ν]
    {A D : Set X} {B : Set U} {π : X → U} {L : ℝ≥0} {q : X × U → X}
    {f : X ≃ X} {t R k du C₁ C₂ : ℝ}

omit [BorelSpace U] in
/-- For each ball the mass of its preimage in the product is at most
the mass of all possible centers times the parameter ball bound. -/
theorem tube_slicing_ball
    (hπ : LipschitzOnWith L π D) (hq : Measurable q) (hν : ∀ᵐ u ∂ν, u ∈ B)
    (hmap : ∀ x ∈ A, ∀ u ∈ B, q (x,u) ∈ D ∩ Tube f t R x ∧ π (q (x,u)) = u)
    (hv : ∀ z r, 0 < r → ν.real (ball z r) ≤ C₁ * r ^ du)
    (z : X) (r : ℝ) (hr : 0 < r) :
    (((μ.restrict A).prod ν).map q).real (ball z r) ≤
      μ.real {x | x ∈ A ∧ ∃ y ∈ Tube f t R x, dist y z < r} *
        (|C₁| * (((2 * (L : ℝ) + 1) * r) ^ du)) := by
  let E := {x | x ∈ A ∧ ∃ y ∈ Tube f t R x, dist y z < r}
  let s := q ⁻¹' ball z r ∩ A ×ˢ B
  let c : ℝ := 2 * (L : ℝ) + 1
  have hc : 0 < c := by unfold c; positivity
  have he : (((μ.restrict A).prod ν).map q).real (ball z r) = (μ.prod ν).real s := by
    have hprod : (μ.restrict A).prod ν = (μ.prod ν).restrict (A ×ˢ B) := by
      rw [← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem hν]
    rw [Measure.real, Measure.map_apply hq isOpen_ball.measurableSet, hprod,
      Measure.restrict_apply (hq isOpen_ball.measurableSet)]
    rfl
  rw [he]
  change (μ.prod ν).real s ≤ μ.real E * (|C₁| * ((c * r) ^ du))
  rcases s.eq_empty_or_nonempty with h | ⟨⟨a,v⟩, h⟩
  · rw [h, measureReal_empty]
    exact mul_nonneg measureReal_nonneg
      (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (mul_pos hc hr).le _))
  have hsub : s ⊆ E ×ˢ ball v (c * r) := by
    rintro ⟨x,u⟩ ⟨hx, hxA, huB⟩
    have hx' := hmap x hxA u huB
    have ha' := hmap a h.2.1 v h.2.2
    have hxz : dist (q (x,u)) z < r := hx
    have haz : dist (q (a,v)) z < r := h.1
    refine ⟨⟨hxA, q (x,u), hx'.1.2, hxz⟩, mem_ball.mpr ?_⟩
    have hl := hπ.dist_le_mul _ hx'.1.1 _ ha'.1.1
    rw [hx'.2, ha'.2] at hl
    have hd : dist (q (x,u)) (q (a,v)) ≤ 2 * r :=
      (dist_triangle_right _ _ z).trans (by linarith)
    refine hl.trans_lt ((mul_le_mul_of_nonneg_left hd L.coe_nonneg).trans_lt ?_)
    unfold c
    linarith
  refine (measureReal_mono hsub).trans ?_
  rw [measureReal_prod_prod]
  exact mul_le_mul_of_nonneg_left ((hv v _ (mul_pos hc hr)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (mul_pos hc hr).le _)))
    measureReal_nonneg

omit [BorelSpace U] in
/-- Adding the transverse exponent to the parameter exponent yields the
ambient ball growth estimate. -/
theorem tube_slicing_bound
    (hπ : LipschitzOnWith L π D) (hq : Measurable q) (hν : ∀ᵐ u ∂ν, u ∈ B)
    (hmap : ∀ x ∈ A, ∀ u ∈ B, q (x,u) ∈ D ∩ Tube f t R x ∧ π (q (x,u)) = u)
    (hv : ∀ z r, 0 < r → ν.real (ball z r) ≤ C₁ * r ^ du)
    (hh : ∀ z r, 0 < r → μ.real {x | x ∈ A ∧ ∃ y ∈ Tube f t R x, dist y z < r} ≤
      C₂ * r ^ (k - du)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z r, 0 < r →
      (((μ.restrict A).prod ν).map q).real (ball z r) ≤ C * r ^ k := by
  let c : ℝ := 2 * (L : ℝ) + 1
  have hc : 0 < c := by unfold c; positivity
  refine ⟨|C₂| * |C₁| * c ^ du + 1, by positivity, ?_⟩
  intro z r hr
  refine (tube_slicing_ball (μ := μ) (A := A) hπ hq hν hmap hv z r hr).trans ?_
  have htrans := (hh z r hr).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hr.le _))
  refine (mul_le_mul_of_nonneg_right htrans
    (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (mul_pos hc hr).le du))).trans ?_
  rw [Real.mul_rpow hc.le hr.le]
  have hpow : r ^ (k - du) * r ^ du = r ^ k := by
    rw [← Real.rpow_add hr, sub_add_cancel]
  calc
    _ = (|C₂| * |C₁| * c ^ du) * (r ^ (k - du) * r ^ du) := by ring
    _ ≤ _ := by
      rw [hpow]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.rpow_nonneg hr.le _)

/-- A family continuous on the compact block has a Borel extension.
The ball estimate is independent of its values off the block. -/
theorem exists_measurable_tube_slicing [CompactSpace X] [SecondCountableTopology U]
    (hA : IsCompact A) (hB : IsCompact B) (hπ : LipschitzOnWith L π D)
    (hq : ContinuousOn q (A ×ˢ B)) (hν : ∀ᵐ u ∂ν, u ∈ B)
    (hmap : ∀ x ∈ A, ∀ u ∈ B, q (x,u) ∈ D ∩ Tube f t R x ∧ π (q (x,u)) = u)
    (hv : ∀ z r, 0 < r → ν.real (ball z r) ≤ C₁ * r ^ du)
    (hh : ∀ z r, 0 < r → μ.real {x | x ∈ A ∧ ∃ y ∈ Tube f t R x, dist y z < r} ≤
      C₂ * r ^ (k - du)) :
    ∃ Q : X × U → X, Measurable Q ∧ EqOn Q q (A ×ˢ B) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ z r, 0 < r →
        (((μ.restrict A).prod ν).map Q).real (ball z r) ≤ C * r ^ k := by
  classical
  let Q := (A ×ˢ B).piecewise q Prod.fst
  have hm : Measurable Q := hq.measurable_piecewise continuous_fst.continuousOn
    (hA.measurableSet.prod hB.measurableSet)
  have he : EqOn Q q (A ×ˢ B) := (A ×ˢ B).piecewise_eqOn _ _
  refine ⟨Q, hm, he, tube_slicing_bound (A := A) hπ hm hν ?_ hv hh⟩
  intro x hx u hu
  rw [he (show (x,u) ∈ A ×ˢ B from ⟨hx, hu⟩)]
  exact hmap x hx u hu

end InvariantGraphs
