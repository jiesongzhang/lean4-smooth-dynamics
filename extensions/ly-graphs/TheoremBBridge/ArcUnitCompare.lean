import TheoremBBridge.ArcUnitLimits
import TheoremBBridge.CUFinalAngle

/-!
# Comparing open arc intervals with intrinsic leaf balls

Only the range of small radii depends on the center. The two comparison
factors come from the same arc map. The interval is open at both ends.
-/

open Filter Set InvariantGraphs SmoothDynamics.GrowthTransport
open scoped Topology

namespace LedrappierYoung.StrongArc.ArcMap

variable {X Z : Type} [MetricSpace X] [MetricSpace Z]
    {f : X ≃ X} {x : X} {arc : X → ℝ → X} {φ : X → Z}
    {τ t a κ : ℝ} {u : X → ℝ} (C : ArcMap f arc τ u)

theorem interval_bounds (hu : ∀ z, 1 ≤ u z) (ht : 0 < t) (hta : t < a)
    (hx : HasRate (fun n => pastProduct f u n x) a) (hcov : C.CoversAt t x) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      leafBall f t ((C.B+1)⁻¹*r) x ⊆ arc x '' Ioo (-r) r ∧
      arc x '' Ioo (-r) r ⊆ leafBall f t (C.B*r) x := by
  obtain ⟨δ,hδ,hcover⟩ := hcov
  have hp := C.pos
  have hc : C.B * (C.B+1)⁻¹ < 1 := by
    rw [← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr (lt_add_one _)
  filter_upwards [Ioo_mem_nhdsGT hδ,Ioo_mem_nhdsGT C.hr] with r hr hr'
  have hsmall : C.B * ((C.B+1)⁻¹*r) < r := by
    rw [← mul_assoc]
    exact mul_lt_of_lt_one_left hr.1 hc
  have hpos : 0 < (C.B+1)⁻¹*r := mul_pos (by positivity) hr.1
  have hδ' := (le_mul_of_one_le_left hpos.le C.hB).trans ((hsmall.trans hr.2).le)
  constructor
  · intro y hy
    obtain ⟨s,hs,he⟩ := hcover _ hpos hδ' y hy
    exact ⟨s,abs_lt.mp (hs.trans_lt hsmall),he⟩
  rintro _ ⟨s,hs,rfl⟩
  have hv := abs_lt.mpr hs
  exact C.mem_ball_at hu ht hta hx (hv.trans hr'.2).le (mul_lt_mul_of_pos_left hv hp)

open LedrappierYoung.Vertical

/-- Pass from an intrinsic oscillation exponent to the same exponent
on the signed parameters. A unit-speed parameter gives arclength. -/
theorem interval_angle (hu : ∀ z, 1 ≤ u z) (ht : 0 < t) (hta : t < a)
    (hx : HasRate (fun n => pastProduct f u n x) a) (hcov : C.CoversAt t x)
    (hκ : 0 < κ)
    (h : Tendsto (fun r => Real.log (arcAngleOsc f t φ x r) / Real.log r)
      (𝓝[>] 0) (𝓝 κ)) :
    let ω := fun r => sSup ((fun s => chordAngle (dist (φ x) (φ (arc x s)))) '' Ioo (-r) r)
    (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < ω r) ∧
      Tendsto (fun r => Real.log (ω r) / Real.log r) (𝓝[>] 0) (𝓝 κ) := by
  intro ω
  have hp := C.pos
  refine log_radius_squeeze (a := (C.B+1)⁻¹) (by positivity) hp hκ h ?_
  let e := fun y => chordAngle (dist (φ x) (φ y))
  have hb (A : Set X) : BddAbove (e '' A) := by
    refine ⟨Real.pi,?_⟩
    rintro _ ⟨y,_,rfl⟩
    unfold e chordAngle
    linarith only [Real.arcsin_le_pi_div_two (dist (φ x) (φ y) / 2)]
  filter_upwards [C.interval_bounds hu ht hta hx hcov,Ioo_mem_nhdsGT C.hr] with r hsub hr
  have hpos : 0 < (C.B+1)⁻¹*r := mul_pos (by positivity) hr.1
  have hw : ω r = sSup (e '' (arc x '' Ioo (-r) r)) := by
    rw [image_image]
  rw [hw]
  exact ⟨arcAngleOsc_nonneg f φ x t hpos,
    csSup_le_csSup (hb _) (Set.Nonempty.image e ⟨x,mem_leafBall_self hpos⟩)
      (image_mono hsub.1),
    csSup_le_csSup (hb _) (((nonempty_Ioo.mpr (neg_lt_self hr.1)).image _).image e)
      (image_mono hsub.2)⟩

end LedrappierYoung.StrongArc.ArcMap
