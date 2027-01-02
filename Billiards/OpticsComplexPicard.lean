module

public import Billiards.OpticsComplexField

@[expose] public section

/-!
# The Picard hypotheses on every sufficiently small beam

We use the Schwarz lemma on balls lying strictly inside the common
domain. It gives one Lipschitz bound for all finite and infinite plans.
-/

noncomputable section

open Metric Set

namespace Billiards.Optics.CRow

/-- A simultaneous upper bound for the slope, its Lipschitz constant
on a smaller box and the exponential localization coefficient. -/
def constant (ε L : ℝ) := 1 + 8*L + 2*L/(ε/2)

variable {ε L : ℝ} (H : Scope ε L) {ρ : ℂ}

section
include H

theorem Scope.one_le : 1 ≤ constant ε L := by
  have hl := H.lip_pos
  have he := H.pos
  unfold constant
  linarith [show 0 < 2*L/(ε/2) by positivity]

theorem Scope.le_const : L ≤ constant ε L := by
  have hl := H.lip_pos
  have he := H.pos
  unfold constant
  linarith [show 0 < 2*L/(ε/2) by positivity]

theorem Scope.field_lip (s : Scheme) (hρ : ‖ρ‖ < ε) {x u y : Point}
    (hx : ‖x-center‖ ≤ ε/8) (hu : ‖u-center‖ ≤ ε/8) (hy : ‖y‖ < ε) :
    ‖s.field ρ x y - s.field ρ u y‖ ≤ constant ε L * ‖x-u‖ := by
  have he := H.pos
  have hi (w : Point) (h : w ∈ ball u (ε/2)) : ‖w-center‖ < ε := by
    rw [mem_ball,dist_eq_norm] at h
    linarith [norm_sub_le_norm_sub_add_norm_sub w u center]
  have hd : DifferentiableOn ℂ (fun w => s.field ρ w y) (ball u (ε/2)) := by
    intro w hw
    have h₁ : DifferentiableAt ℂ (fun z => (z,y)) w :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact ((H.field_hol s hρ (hi w hw) hy).comp w h₁).differentiableWithinAt
  have hmap : MapsTo (fun w => s.field ρ w y) (ball u (ε/2))
      (closedBall (s.field ρ u y) (2*L)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm]
    linarith [norm_sub_le (s.field ρ w y) (s.field ρ u y),
      H.field_bound s hρ (hi w hw) hy, H.field_bound s hρ (by linarith : ‖u-center‖ < ε) hy]
  have hx' : x ∈ ball u (ε/2) := by
    rw [mem_ball,dist_eq_norm]
    rw [norm_sub_rev] at hu
    linarith [norm_sub_le_norm_sub_add_norm_sub x center u]
  have ht := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmap hx'
  rw [dist_eq_norm,dist_eq_norm] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (by unfold constant; linarith [H.lip_pos]) (norm_nonneg _))

end

def height (v : Window) (z : ℂ) : Point := embed v.a + z • embed v.b

def Scheme.ode (s : Scheme) (ρ : ℂ) (v : Window) (z : ℂ) (x : Point) :=
  s.field ρ x (height v z)

theorem height_real (v : Window) (t : ℝ) : height v (t:ℂ) = embed (v.height t) := by
  simp [height, Window.height,embed]

/-- A beam is small in absolute size. No comparison between the two
widths is imposed. -/
structure Fits (v : Window) (ε L : ℝ) : Prop where
  left : 0 < v.b.1
  right : 0 < v.b.2
  anchor : ‖v.x₀-centers‖ ≤ ε/16
  strip : ‖v.a‖ + 2*‖v.b‖ < ε
  width : constant ε L * (v.b.1+v.b.2) ≤ ε/32

variable {v : Window} (hv : Fits v ε L)

include hv in
theorem Fits.height_bound {z : ℂ} (hz : z ∈ disk) : ‖height v z‖ < ε := by
  unfold height
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, embed_norm, embed_norm]
  refine lt_of_le_of_lt ?_ hv.strip
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (disk_iff.mp hz).le (norm_nonneg _))

include hv in
theorem Fits.side_bound {x : Point} (hx : ‖x-embed v.x₀‖ ≤ ε/16) :
    ‖x-center‖ ≤ ε/8 := by
  have he := norm_sub_le_norm_sub_add_norm_sub x (embed v.x₀) center
  rw [embed_dist] at he
  linarith [hv.anchor]

include hv H in
theorem Fits.slope (s : Scheme) (hρ : ‖ρ‖ < ε) :
    SlopeField (s.ode ρ v) (embed v.x₀) (ε/16) (constant ε L) := by
  have he := H.pos
  constructor
  · intro z hz x hx
    have hc : DifferentiableAt ℂ (fun p : ℂ × Point => (p.2,height v p.1)) (z,x) := by
      unfold height
      fun_prop
    have hx' : ‖x-center‖ < ε := by linarith [hv.side_bound hx]
    exact DifferentiableAt.comp (f := fun p : ℂ × Point => (p.2,height v p.1))
      (g := Function.uncurry (s.field ρ)) (z,x) (H.field_hol s hρ hx' (hv.height_bound hz)) hc
  · intro z hz x hx
    have hx' : ‖x-center‖ < ε := by linarith [hv.side_bound hx]
    exact (H.field_bound s hρ hx' (hv.height_bound hz)).trans H.le_const
  · intro z hz x u hx hu
    exact H.field_lip s hρ (hv.side_bound hx) (hv.side_bound hu) (hv.height_bound hz)

include hv H in
theorem Fits.decay (hρ : ‖ρ‖ < ε) {d : ℕ} (hd : d%2 = 1) :
    ∀ z ∈ disk, ∀ x, ‖x-embed v.x₀‖ ≤ ε/16 →
      ‖(Scheme.finite d).ode ρ v z x - Scheme.limit.ode ρ v z x‖ ≤
        constant ε L * (1 / 2^(d+1)) := by
  intro z hz x hx
  have hx' : ‖x-center‖ < ε := by linarith [H.pos,hv.side_bound hx]
  have hk : 8*L ≤ constant ε L := by
    have he := H.pos
    have hl := H.lip_pos
    unfold constant
    linarith [show 0 < 2*L/(ε/2) by positivity]
  refine (H.field_decay hρ hx' (hv.height_bound hz) hd).trans ?_
  rw [show L * err d = (8*L)*(1 / 2^(d+1)) by
    rw [err,div_pow,one_pow,pow_succ]
    ring]
  exact mul_le_mul_of_nonneg_right hk (by positivity)

include H hv in
theorem Fits.picard (s : Scheme) (hρ : ‖ρ‖ < ε) :
    DiskPicard (scaleField (s.ode ρ v) v.b.1 v.b.2) (embed v.x₀) (ε/16) :=
  (hv.slope H s hρ).picard (by linarith [H.pos]) hv.left hv.right
    (by linarith [hv.width]) (by linarith [hv.width,H.small])

end Billiards.Optics.CRow
