import TheoremBBridge.VerticalGerm

/-!
# Selecting a family of lifted center solutions

The slope bound ensures that every selected curve starting in the
middle half of a rectangle stays in the rectangle up to time r.
-/

open Filter MeasureTheory Set InvariantGraphs InvariantGraphs.CenterArc
open LedrappierYoung.StrongArc TopologicalSpace
open scoped Topology ContDiff NNReal

namespace LedrappierYoung.Vertical

noncomputable section

variable {X V : Type} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X ≃ X} {v : X → ℝ} {arc : X → ℝ → X} {P : CenterLift f v V}
    {u : V →L[ℝ] ℝ} {chart : ℝ × ℝ → X} {base : V} {ρ H t y : ℝ}

namespace PlanarDisk

variable (B : PlanarDisk P arc) {r : ℝ}

private def branch (hr : 0 < r) (hR : r ≤ B.ρ) (y : ℝ) (hy : y ∈ Icc (-(r/2)) (r/2)) :
    CenterTrace P B.u B.base B.chart B.ρ B.H 0 y :=
  B.center 0 y (by
    obtain ⟨hl, hu⟩ := hy
    exact ⟨show (0:ℝ) ∈ Icc (-B.ρ) B.ρ from ⟨by linarith, by linarith⟩,
      show y ∈ Icc (-B.ρ) B.ρ from ⟨by linarith, by linarith⟩⟩)

private def solution (hr : 0 < r) (hR : r ≤ B.ρ) (y : ℝ) : ℝ → ℝ := by
  classical
  exact if hy : y ∈ Icc (-(r/2)) (r/2) then
    (B.branch hr hR y hy).ordinate else fun _ => 0

private theorem solution_eq (hr : 0 < r) (hR : r ≤ B.ρ) (y : ℝ)
    (hy : y ∈ Icc (-(r/2)) (r/2)) :
    B.solution hr hR y = (B.branch hr hR y hy).ordinate := by
  classical
  simp only [solution, dite_eq_left hy]

private theorem domain (hr : 0 < r) (hR : r ≤ B.ρ) :
    Icc 0 r ⊆ Ioo (-2*B.ρ) (2*B.ρ) := by
  rintro t ⟨ht,ht'⟩
  constructor <;> linarith

private theorem stays (hr : 0 < r) (hR : r ≤ B.ρ) (y : ℝ)
    (hy : y ∈ Icc (-(r/2)) (r/2)) (s : ℝ) (hs : s ∈ Icc 0 r) :
    (s,B.solution hr hR y s) ∈ square r := by
  rw [B.solution_eq hr hR y hy]
  let C := B.branch hr hR y hy
  have h : |C.ordinate s - C.ordinate 0| ≤ (1/3) * |s-0| :=
    (SmoothDynamics.slope_bound (u := C.ordinate) (L := 1/3)
      (fun t ht => ⟨_, C.hasDeriv (B.domain hr hR ht), B.tilt _⟩)).2
        _ hs 0 (left_mem_Icc.mpr hr.le)
  have h0 : C.ordinate 0 = y := C.start
  rw [h0, sub_zero, abs_of_nonneg hs.1] at h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  exact ⟨show s ∈ Icc (-r) r from ⟨by linarith [hs.1],hs.2⟩,
    show C.ordinate s ∈ Icc (-r) r from
      ⟨by linarith [hy.1, hs.2], by linarith [hy.2, hs.2]⟩⟩

def flow (hr : 0 < r) (hR : r ≤ B.ρ) : Flow B.field (square r) where
  A := Icc (-(r/2)) (r/2)
  measA := measurableSet_Icc
  interval := ⟨_,_,by linarith,Subset.rfl⟩
  T := r
  time := hr
  flow := B.solution hr hR
  start := fun y hy => by
    rw [B.solution_eq hr hR y hy]
    exact (B.branch hr hR y hy).start
  stays := B.stays hr hR
  ode := fun y hy s hs => by
    rw [B.solution_eq hr hR y hy]
    exact (B.branch hr hR y hy).hasDeriv (B.domain hr hR hs)
  K := 1/3
  Kpos := by norm_num
  speed := fun _ _ _ _ => B.tilt _

theorem lifted (hr : 0 < r) (hR : r ≤ B.ρ) :
    ∀ y ∈ (B.flow hr hR).A, ∃ γ : ℝ → V, ContDiff ℝ 1 γ ∧
      Tangent P.proj P.e γ 0 (B.flow hr hR).T ∧
      ∀ s ∈ Icc 0 (B.flow hr hR).T,
        P.proj (γ s) = B.chart (s,(B.flow hr hR).flow y s) := by
  intro y hy
  let C := B.branch hr hR y hy
  refine ⟨C.γ, C.smooth.of_le (by decide), fun s hs => C.tangent _ (B.domain hr hR hs), ?_⟩
  intro s hs
  change P.proj (C.γ s) = B.chart (s,B.solution hr hR y s)
  rw [B.solution_eq hr hR y hy]
  exact C.projected s (B.domain hr hR hs)

end PlanarDisk

end
end LedrappierYoung.Vertical
