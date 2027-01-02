module

public import Billiards.OpticsSides

@[expose] public section

/-!
# Complexification of a geometric Jacobi row

Over the complex plane of pairs we use the bilinear square x²+y². The
choice of logarithm in the normalizing factor agrees with the positive
real square root along nonzero real vectors. We verify local regularity
at the projected base chords of every admissible real row.
-/

noncomputable section

open Filter Topology Metric
open scoped InnerProductSpace NNReal

namespace Billiards.Optics

namespace CRow

abbrev Point := ℂ × ℂ

def square (z : Point) : ℂ := z.1^2 + z.2^2

def direction (z : Point) : Point :=
  Complex.exp (-(Complex.log (square z))/2) • z

def angles (p : Point × Point) : Point :=
  direction (direction p.1 + direction p.2)

theorem direction_C1 {z : Point} (hz : square z ∈ Complex.slitPlane) :
    ContDiffAt ℂ 1 direction z := by
  have hs : ContDiffAt ℂ 1 square z := by unfold square; fun_prop
  have hl : ContDiffAt ℂ 1 (fun w => Complex.log (square w)) z :=
    (Complex.contDiffAt_log hz).comp z hs
  have he : ContDiffAt ℂ 1 (fun w => Complex.exp (-(Complex.log (square w))/2)) z := by
    have hd : ContDiffAt ℂ 1 (fun w => -(Complex.log (square w))/2) z :=
      hl.neg.div_const _
    exact Complex.contDiff_exp.contDiffAt.comp z hd
  exact he.smul contDiffAt_id

theorem inverse_factor {r : ℝ} (hr : 0 < r) :
    Complex.exp (-(Complex.log ((r^2:ℝ):ℂ))/2) = ((r⁻¹:ℝ):ℂ) := by
  rw [← Complex.ofReal_log (sq_nonneg r), Real.log_pow]
  push_cast
  rw [show -(2 * (Real.log r : ℂ)) / 2 = -(Real.log r : ℂ) by ring,
    Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hr]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def proj (f : Frame E) (x : E) : Point :=
  ((⟪x,f.H⟫_ℝ:ℂ),(⟪x,f.V⟫_ℝ:ℂ))

theorem proj_add (f : Frame E) (x y : E) : proj f (x+y) = proj f x + proj f y := by
  ext <;> simp [proj, inner_add_left]

theorem proj_scale (f : Frame E) (r : ℝ) (x : E) :
    proj f (r • x) = (r:ℂ) • proj f x := by
  ext <;> simp [proj, real_inner_smul_left]

theorem proj_bound (f : Frame E) (x : E) : ‖proj f x‖ ≤ ‖x‖ := by
  rw [proj, Prod.norm_def]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact max_le (by simpa [f.h_unit] using abs_real_inner_le_norm x f.H)
    (by simpa [f.v_unit] using abs_real_inner_le_norm x f.V)

/-- Parseval's identity for an orthonormal frame spanning the plane. -/
def Planar (f : Frame E) : Prop :=
  ∀ x, ⟪x,f.H⟫_ℝ^2 + ⟪x,f.V⟫_ℝ^2 = ‖x‖^2

variable {f : Frame E}

theorem Planar.square_eq (h : Planar f) (x : E) : square (proj f x) = ((‖x‖^2:ℝ):ℂ) := by
  rw [← h x]
  unfold square proj
  push_cast
  rfl

theorem Planar.regular (h : Planar f) {x : E} (hx : 0 < ‖x‖) :
    square (proj f x) ∈ Complex.slitPlane := by
  rw [h.square_eq]
  exact Or.inl (by rw [Complex.ofReal_re]; positivity)

theorem Planar.normalize (h : Planar f) {x : E} (hx : 0 < ‖x‖) :
    direction (proj f x) = proj f (dir x) := by
  rw [direction, h.square_eq, inverse_factor hx, dir, proj_scale]

def projectRow (f : Frame E) (D : Row E) := (proj f D.a, proj f D.b)

theorem row_nonzero (D : Row E) : 0 < ‖dir D.a + dir D.b‖ := by
  have h := norm_add_sq_real (dir D.a) (dir D.b)
  rw [norm_dir (lt_of_lt_of_le zero_lt_one D.leftLength),
    norm_dir (lt_of_lt_of_le zero_lt_one D.rightLength)] at h
  nlinarith [D.aperture, norm_nonneg (dir D.a + dir D.b)]

theorem Planar.angles_C1 (h : Planar f) (D : Row E) :
    ContDiffAt ℂ 1 angles (projectRow f D) := by
  have ha : 0 < ‖D.a‖ := lt_of_lt_of_le zero_lt_one D.leftLength
  have hb : 0 < ‖D.b‖ := lt_of_lt_of_le zero_lt_one D.rightLength
  have h₁ : ContDiffAt ℂ 1 direction (projectRow f D).1 := direction_C1 (h.regular ha)
  have h₂ : ContDiffAt ℂ 1 direction (projectRow f D).2 := direction_C1 (h.regular hb)
  have hd : ContDiffAt ℂ 1 (fun p : Point × Point => direction p.1 + direction p.2)
      (projectRow f D) :=
    (h₁.comp (projectRow f D) contDiffAt_fst).add (h₂.comp (projectRow f D) contDiffAt_snd)
  have hs : square (direction (proj f D.a) + direction (proj f D.b)) ∈ Complex.slitPlane := by
    rw [h.normalize ha, h.normalize hb, ← proj_add]
    exact h.regular (row_nonzero D)
  exact ContDiffAt.comp (f := fun p : Point × Point => direction p.1 + direction p.2)
    (g := direction) (projectRow f D) (direction_C1 hs) hd

theorem Planar.angles_bound (h : Planar f) (D : Row E) :
    ‖angles (projectRow f D)‖ ≤ 1 := by
  have ha : 0 < ‖D.a‖ := lt_of_lt_of_le zero_lt_one D.leftLength
  have hb : 0 < ‖D.b‖ := lt_of_lt_of_le zero_lt_one D.rightLength
  change ‖direction (direction (proj f D.a) + direction (proj f D.b))‖ ≤ 1
  rw [h.normalize ha, h.normalize hb, ← proj_add, h.normalize (row_nonzero D)]
  exact (proj_bound _ _).trans (norm_dir_le _)

/-- On a complex neighborhood of an admissible base row the simultaneous
reflection formula is defined holomorphically, bounded and Lipschitz. -/
structure Chart (p : Point × Point) (δ L : ℝ) : Prop where
  radius : 0 < δ
  lip_pos : 0 < L
  hol : ∀ q, ‖q-p‖ < δ → DifferentiableAt ℂ angles q
  bound : ∀ q, ‖q-p‖ < δ → ‖angles q‖ ≤ 2
  lip : ∀ q r, ‖q-p‖ < δ → ‖r-p‖ < δ → ‖angles q - angles r‖ ≤ L*‖q-r‖

theorem Planar.chart (h : Planar f) (D : Row E) :
    ∃ δ L, Chart (projectRow f D) δ L := by
  let p := projectRow f D
  have hc : ContDiffAt ℂ 1 angles p := h.angles_C1 D
  obtain ⟨d,U,hU,hcont,hder⟩ := contDiffAt_one_iff.mp hc
  have hs : HasStrictFDerivAt angles (d p) p :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (eventually_of_mem hU hder) (hcont.continuousAt hU)
  obtain ⟨K,W,hW,hLip⟩ := hs.exists_lipschitzOnWith
  have hlt : ‖angles p‖ < 2 := lt_of_le_of_lt (h.angles_bound D) (by norm_num)
  have hb : {q | ‖angles q‖ < 2} ∈ 𝓝 p :=
    hc.continuousAt.norm (gt_mem_nhds hlt)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (inter_mem hW hb))
  have hin {q : Point × Point} (hq : ‖q-p‖ < δ) : q ∈ U ∩ (W ∩ {q | ‖angles q‖ < 2}) :=
    hd (by rw [mem_ball, dist_eq_norm]; exact hq)
  refine ⟨δ,(K:ℝ)+1,hδ,by positivity,?_,?_,?_⟩
  · exact fun q hq => (hder q (hin hq).1).differentiableAt
  · exact fun q hq => (show ‖angles q‖ < 2 from (hin hq).2.2).le
  · intro q r hq hr
    have hm := hLip.dist_le_mul q (hin hq).2.1 r (hin hr).2.1
    rw [dist_eq_norm, dist_eq_norm] at hm
    linarith [norm_nonneg (q-r)]

end CRow
end Billiards.Optics
