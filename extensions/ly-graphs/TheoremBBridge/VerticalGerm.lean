import TheoremBBridge.VerticalCurves

/-!
# One disk supplies a family of shrinking patches

The data consist of individual center curves and transverse strong
graphs through the points of a fixed rectangle. The center curves
provide a local flow by selection, without any joint continuity or
uniqueness of solutions of the center ODE.
-/

open Filter MeasureTheory Set InvariantGraphs InvariantGraphs.CenterArc
open LedrappierYoung.StrongArc TopologicalSpace
open scoped Topology ContDiff NNReal

namespace LedrappierYoung.Vertical

noncomputable section

variable {X V : Type} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X ≃ X} {v : X → ℝ} {arc : X → ℝ → X} {P : CenterLift f v V}
    {u : V →L[ℝ] ℝ} {chart : ℝ × ℝ → X} {base : V} {ρ H t y : ℝ}

def square (r : ℝ) : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-r) r

/-- Geometric data near the middle of one projected disk. -/
structure PlanarDisk (P : CenterLift f v V) (arc : X → ℝ → X) where
  base : V
  u : V →L[ℝ] ℝ
  tilt : ∀ x, |P.slope u x| ≤ 1/3
  chart : ℝ × ℝ → X
  ρ : ℝ
  pos : 0 < ρ
  H : ℝ
  nonneg : 0 ≤ H
  center : ∀ t y : ℝ, (t,y) ∈ square ρ → CenterTrace P u base chart ρ H t y
  strong : ∀ t y : ℝ, (t,y) ∈ square ρ → StrongTrace arc chart ρ H t y

namespace PlanarDisk

variable (B : PlanarDisk P arc) {r : ℝ}

/-- The planar vector field is the ratio of fixed linear coordinates. -/
def field (t y : ℝ) : ℝ := P.slope B.u (B.chart (t,y))

def bound : ℝ := max (‖B.u‖ * B.H) (max B.H (P.slopeConstant B.u))

theorem bound_nonneg : 0 ≤ B.bound :=
  B.nonneg.trans ((le_max_left _ _).trans (le_max_right _ _))

theorem mono (hr : r ≤ B.ρ) : square r ⊆ square B.ρ :=
  prod_mono (Icc_subset_Icc (neg_le_neg hr) hr) (Icc_subset_Icc (neg_le_neg hr) hr)

theorem graphs (hr : 5*r ≤ B.ρ) {t y z : ℝ}
    (hy : (t,y) ∈ square r) (hz : (t,z) ∈ square r) :
    Nonempty (Graphs arc P.observation B.chart B.field B.bound t y z) := by
  obtain ⟨⟨ht,ht'⟩,⟨hy₁,hy₂⟩⟩ := hy
  obtain ⟨_,⟨hz₁,hz₂⟩⟩ := hz
  change -r ≤ t at ht
  change t ≤ r at ht'
  change -r ≤ y at hy₁
  change y ≤ r at hy₂
  change -r ≤ z at hz₁
  change z ≤ r at hz₂
  have hle : r ≤ B.ρ := by linarith
  let C := B.center t y (B.mono hle ⟨⟨ht,ht'⟩,hy₁,hy₂⟩)
  let S := B.strong t z (B.mono hle ⟨⟨ht,ht'⟩,hz₁,hz₂⟩)
  have hc : Icc (t-2*r) (t+2*r) ⊆ Ioo (-2*B.ρ) (2*B.ρ) := by
    rintro a ⟨ha,hb⟩
    constructor <;> linarith [B.pos]
  have hs : Icc (z-2*(2*r)) (z+2*(2*r)) ⊆ Icc (-B.ρ) B.ρ := by
    rintro b ⟨ha,hb⟩
    constructor <;> linarith
  refine ⟨⟨2*r, abs_le.mpr ⟨by linarith,by linarith⟩, C.ordinate, S.pos, S.signed,
    ⟨C.start, S.start, S.zero⟩, fun a ha => ⟨C.hasDeriv (hc ha), B.tilt _⟩,
    ?_, fun b hb => S.tilt b (hs hb), ?_, fun b hb => S.eq_arc b (hs hb), ?_⟩⟩
  · intro a ha
    obtain ⟨b, hd, hb⟩ := C.slope_deriv (hc ha)
    exact ⟨b, hd, hb.trans (le_max_left _ _)⟩
  · intro b hb
    obtain ⟨a, hd, ha⟩ := S.speed b (hs hb)
    exact ⟨a,hd,ha.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  · intro b _
    rw [dist_comm]
    exact (P.slope_dist B.u _ _).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) dist_nonneg)

end PlanarDisk

end
end LedrappierYoung.Vertical
