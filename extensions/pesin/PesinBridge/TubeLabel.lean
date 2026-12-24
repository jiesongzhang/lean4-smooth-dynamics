module

public import PesinBridge.TubeCode
public import PesinBridge.TubeClearance
public import SmoothDynamics.Subordinate
import Mathlib.Tactic.Linarith

/-!
# Tube labels with locally constant past names

Use the code of all tubes over the block inside a suitable neighborhood
of it, and one extra symbol outside. The gap between the two block radii
forces the code to be constant along short tube segments inside the
neighborhood. A radius with backward clearance then protects every
symbol in the past name at once.
-/

@[expose] public section

open MeasureTheory Set
open SmoothDynamics.Subordinate

namespace InvariantGraphs

variable {X : Type*} [MetricSpace X] {f : X ≃ X} {A : Set X} {t R r : ℝ}

/-- The two relevant centers belong to the block. The radius gap
collapses the path between them to a single step of radius R. -/
private theorem tube_block_step (hR : 0 < R) (hr : r ∈ Ioo R (2 * R))
    (hblock : ∀ x ∈ A, ∀ y ∈ A, y ∈ Tube f t (10 * R) x → y ∈ Tube f t R x)
    {u x y : X} (hu : u ∈ A) (hx : x ∈ Tube f t (4 * R) u)
    (hy : y ∈ Tube f t R x) (hnear : tubeDist f t R A y < r) :
    y ∈ Tube f t (4 * R) u := by
  obtain ⟨v, hv, hyv⟩ := exists_center_of_tubeDist_lt (by linarith [hr.2]) hnear
  have huv := hblock u hu v hv
    (tube_mono (by linarith [hr.2]) (tube_add (tube_add hx hy) (tube_symm hyv)))
  exact tube_mono (by linarith [hr.2]) (tube_add huv hyv)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

/-- A block label whose past is constant on a tube about almost every point. -/
theorem exists_tube_label [IsProbabilityMeasure μ] (hi : MeasurePreserving f.symm μ μ)
    (hc : Continuous f.symm) (hA : IsCompact A) (ht : 0 < t) (hR : 0 < R)
    (hblock : ∀ x ∈ A, ∀ y ∈ A, y ∈ Tube f t (10 * R) x → y ∈ Tube f t R x) :
    ∃ c : X → Bool × (ℕ → Bool), Measurable c ∧
      (∀ᵐ x ∂μ, ∃ δ : ℝ, 0 < δ ∧ Tube f t δ x ⊆ {y | past f c y = past f c x}) ∧
      ∀ x ∈ A, {y | c y = c x} ⊆ Tube f t (4 * R) x := by
  obtain ⟨r, hr, hclear⟩ := exists_tube_clearance hi hc hA ht hR
  obtain ⟨d, hd, he⟩ := exists_tube_code hc hA t (4 * R)
  let c (x : X) : Bool × (ℕ → Bool) :=
    if tubeDist f t R A x < r then (true, d x) else (false, fun _ => false)
  have hm : Measurable c :=
    Measurable.ite (measurableSet_lt (measurable_tubeDist hc hA t R) measurable_const)
      (measurable_const.prodMk hd) measurable_const
  have hconst {x y : X} (h : tubeDist f t R A y < r ↔ tubeDist f t R A x < r)
      (hy : y ∈ Tube f t R x) : c y = c x := by
    by_cases hx : tubeDist f t R A x < r
    · have heq : d y = d x := by
        apply (he y x).mpr
        intro u hu
        exact ⟨fun h' => tube_block_step hR hr hblock hu h' (tube_symm hy) hx,
          fun h' => tube_block_step hR hr hblock hu h' hy (h.mpr hx)⟩
      simp only [c, ite_eq_left hx, ite_eq_left (h.mpr hx), heq]
    · simp only [c, ite_eq_right hx, ite_eq_right (h.not.mpr hx)]
  refine ⟨c, hm, ?_, ?_⟩
  · filter_upwards [hclear] with x hx
    obtain ⟨δ, hδ, hgood⟩ := hx
    refine ⟨δ, hδ, fun y hy => ?_⟩
    funext n
    exact hconst (hgood y hy n).1 (hgood y hy n).2
  · intro x hx y hy
    have hx' : tubeDist f t R A x < r := (tubeDist_le_zero hx).trans_lt (hR.trans hr.1)
    have hself : x ∈ Tube f t (4 * R) x := by
      intro i
      rw [dist_self]
      exact mul_nonneg (by positivity) (Real.exp_pos _).le
    change c y = c x at hy
    by_cases hy' : tubeDist f t R A y < r
    · simp only [c, ite_eq_left hx', ite_eq_left hy', Prod.mk.injEq, true_and] at hy
      exact ((he y x).mp hy x hx).mpr hself
    · simp [c, hy', hx'] at hy

end InvariantGraphs
