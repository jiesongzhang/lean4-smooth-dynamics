module

public import Mathlib

@[expose] public section

/-!
# Circular mirrors: reflection and the Jacobi estimate

One row corresponds to a reflection at c + ρ • x. Both unperturbed
chords point *towards* the vertex, so that the outgoing velocity is minus
the second unit chord. An endpoint outside the caps has displacement zero.

The cap radius is at most 1/1024, the two base lengths are at least 1, and
the cosine of the angle between the base directions is at least 3/5.
These strict margins include the limiting geometry of §3.
-/

noncomputable section

open scoped InnerProductSpace

namespace Billiards.Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit direction, with value zero at zero. -/
def dir (x : E) : E := ‖x‖⁻¹ • x

theorem norm_dir {x : E} (hx : 0 < ‖x‖) : ‖dir x‖ = 1 := by
  rw [dir, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ hx.ne']

theorem norm_dir_le (x : E) : ‖dir x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [dir, h]
  · exact (norm_dir (norm_pos_iff.mpr h)).le

theorem rescale_dir (x : E) : ‖x‖ • dir x = x := by
  by_cases h : x = 0
  · simp [h]
  · rw [dir, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr h).ne', one_smul]

/-- One-sided version, allowing a vanishing second argument. -/
theorem dir_mul_dist_le (x y : E) :
    ‖x‖ * ‖dir x - dir y‖ ≤ 2 * ‖x - y‖ := by
  have h : ‖x‖ • (dir x - dir y) = (x - y) + (‖y‖ - ‖x‖) • dir y := by
    rw [smul_sub, sub_smul, rescale_dir, rescale_dir]
    abel
  calc
    _ = ‖‖x‖ • (dir x - dir y)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
    _ ≤ ‖x - y‖ + ‖(‖y‖ - ‖x‖) • dir y‖ := by rw [h]; exact norm_add_le _ _
    _ ≤ ‖x - y‖ + |‖y‖ - ‖x‖| * 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
      exact norm_dir_le y
    _ ≤ 2 * ‖x - y‖ := by
      rw [abs_sub_comm]
      linarith [abs_norm_sub_norm_le x y]

theorem dir_dist_le {x : E} (hx : (1:ℝ)/2 ≤ ‖x‖) (y : E) :
    ‖dir x - dir y‖ ≤ 4 * ‖x - y‖ := by
  nlinarith [dir_mul_dist_le x y, norm_nonneg (dir x - dir y)]

/-- Reflection of an incident vector in the tangent with unit normal n. -/
def bounce (u n : E) : E := u - (2 * ⟪u, n⟫_ℝ) • n

theorem twice_incidence {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hs : 0 < ‖u + v‖) : 2 * ⟪u, dir (u + v)⟫_ℝ = ‖u + v‖ := by
  have hsq := norm_add_sq_real u v
  rw [hu, hv] at hsq
  rw [dir, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hu]
  field_simp
  nlinarith

theorem bounce_bisector {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hs : 0 < ‖u + v‖) : bounce u (dir (u + v)) = -v := by
  rw [bounce, twice_incidence hu hv hs, rescale_dir]
  abel

/-- The two base displacements, directed from the adjacent centers
(or endpoints) to the center of a mirror. -/
structure Row (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  a : E
  b : E
  leftLength : 1 ≤ ‖a‖
  rightLength : 1 ≤ ‖b‖
  aperture : (3:ℝ)/5 ≤ ⟪dir a, dir b⟫_ℝ

/-- The chord from the displaced neighbor to the displaced vertex. -/
def chord (ρ : ℝ) (a x y : E) : E := a + ρ • (x - y)

/-- A row of the simultaneous normal iteration. Its arguments are the
current, preceding and following displacements, in that order. -/
def Row.update (D : Row E) (ρ : ℝ) (x y z : E) : E :=
  dir (dir (chord ρ D.a x y) + dir (chord ρ D.b x z))

variable {ρ : ℝ} {a x y z : E}

theorem chord_perturb (hr : |ρ| ≤ (1:ℝ)/1024) (a : E) (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) : ‖chord ρ a x y - a‖ ≤ (1:ℝ)/512 := by
  rw [chord, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have ht : ‖x - y‖ ≤ 2 := by linarith [norm_sub_le x y]
  calc
    _ ≤ (1:ℝ)/1024 * 2 := mul_le_mul hr ht (norm_nonneg _) (by norm_num)
    _ = _ := by norm_num

theorem chord_length (hr : |ρ| ≤ (1:ℝ)/1024) (ha : 1 ≤ ‖a‖)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : (1:ℝ)/2 ≤ ‖chord ρ a x y‖ := by
  have hp := chord_perturb hr a hx hy
  have ht := norm_sub_norm_le a (chord ρ a x y)
  rw [norm_sub_rev] at ht
  linarith

theorem chord_unit (hr : |ρ| ≤ (1:ℝ)/1024) (ha : 1 ≤ ‖a‖)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖dir (chord ρ a x y)‖ = 1 :=
  norm_dir (lt_of_lt_of_le (by norm_num) (chord_length hr ha hx hy))

theorem chord_dir_perturb (hr : |ρ| ≤ (1:ℝ)/1024) (ha : 1 ≤ ‖a‖)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖dir (chord ρ a x y) - dir a‖ ≤ (1:ℝ)/128 := by
  linarith [dir_dist_le (chord_length hr ha hx hy) a, chord_perturb hr a hx hy]

omit [InnerProductSpace ℝ E] in
theorem add_dist_le (u v p q : E) :
    ‖(u + v) - (p + q)‖ ≤ ‖u - p‖ + ‖v - q‖ := by
  rw [show u + v - (p + q) = (u - p) + (v - q) by abel]
  exact norm_add_le _ _

namespace Row

variable (D : Row E)

/-- A quantitative lower bound on the outer denominator of the row. -/
theorem no_cancellation (hr : |ρ| ≤ (1:ℝ)/1024)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    (44:ℝ)/25 ≤ ‖dir (chord ρ D.a x y) + dir (chord ρ D.b x z)‖ := by
  have hs := norm_add_sq_real (dir D.a) (dir D.b)
  rw [norm_dir (lt_of_lt_of_le zero_lt_one D.leftLength),
    norm_dir (lt_of_lt_of_le zero_lt_one D.rightLength)] at hs
  have ht : (89:ℝ)/50 ≤ ‖dir D.a + dir D.b‖ := by
    nlinarith [D.aperture, norm_nonneg (dir D.a + dir D.b)]
  set u := dir (chord ρ D.a x y)
  set v := dir (chord ρ D.b x z)
  have hl : ‖u - dir D.a‖ ≤ (1:ℝ)/128 := chord_dir_perturb hr D.leftLength hx hy
  have hr' : ‖v - dir D.b‖ ≤ (1:ℝ)/128 := chord_dir_perturb hr D.rightLength hx hz
  have hrev := norm_sub_norm_le (dir D.a + dir D.b) (u + v)
  rw [norm_sub_rev] at hrev
  linarith [add_dist_le u v (dir D.a) (dir D.b)]

theorem update_unit (hr : |ρ| ≤ (1:ℝ)/1024)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖D.update ρ x y z‖ = 1 :=
  norm_dir (lt_of_lt_of_le (by norm_num) (D.no_cancellation hr hx hy hz))

theorem specular (hr : |ρ| ≤ (1:ℝ)/1024)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    bounce (dir (chord ρ D.a x y)) (D.update ρ x y z) = -dir (chord ρ D.b x z) :=
  bounce_bisector (chord_unit hr D.leftLength hx hy) (chord_unit hr D.rightLength hx hz)
    (lt_of_lt_of_le (by norm_num) (D.no_cancellation hr hx hy hz))

theorem incidence (hr : |ρ| ≤ (1:ℝ)/1024)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    (22:ℝ)/25 ≤ ⟪dir (chord ρ D.a x y), D.update ρ x y z⟫_ℝ := by
  have hs := D.no_cancellation hr hx hy hz
  have hi := twice_incidence (chord_unit hr D.leftLength hx hy)
    (chord_unit hr D.rightLength hx hz) (lt_of_lt_of_le (by norm_num) hs)
  unfold update
  linarith

/-- Whichever of the two neighbors is a cap, its base direction is the
outward axis. The normal is inside the prescribed 30 degree cap since
87/100 exceeds √3/2. -/
theorem normal_cone (hr : |ρ| ≤ (1:ℝ)/1024)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    (87:ℝ)/100 ≤ ⟪dir D.a, D.update ρ x y z⟫_ℝ ∧
    (87:ℝ)/100 ≤ ⟪dir D.b, D.update ρ x y z⟫_ℝ := by
  let n := D.update ρ x y z
  have hn : ‖n‖ = 1 := D.update_unit hr hx hy hz
  have hs := D.no_cancellation hr hx hy hz
  have hi : (22:ℝ)/25 ≤ ⟪dir (chord ρ D.a x y), n⟫_ℝ := D.incidence hr hx hy hz
  have hj : (22:ℝ)/25 ≤ ⟪dir (chord ρ D.b x z), n⟫_ℝ := by
    have h := twice_incidence (chord_unit hr D.rightLength hx hz)
      (chord_unit hr D.leftLength hx hy)
    rw [add_comm (dir (chord ρ D.b x z))] at h
    have ht := h (lt_of_lt_of_le (by norm_num) hs)
    dsimp [n, update]
    linarith
  have hl := real_inner_le_norm (dir (chord ρ D.a x y) - dir D.a) n
  have hr' := real_inner_le_norm (dir (chord ρ D.b x z) - dir D.b) n
  rw [inner_sub_left, hn, mul_one] at hl hr'
  constructor
  · linarith [chord_dir_perturb hr D.leftLength hx hy]
  · linarith [chord_dir_perturb hr D.rightLength hx hz]

end Row

theorem chord_dir_dist {x' y' : E} {r : ℝ} (hr : |ρ| ≤ (1:ℝ)/1024)
    (ha : 1 ≤ ‖a‖) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hd : ‖x - x'‖ ≤ r) (he : ‖y - y'‖ ≤ r) :
    ‖dir (chord ρ a x y) - dir (chord ρ a x' y')‖ ≤ r/128 := by
  have hu : ‖(x - y) - (x' - y')‖ ≤ 2 * r := by
    rw [show x - y - (x' - y') = (x - x') - (y - y') by abel]
    linarith [norm_sub_le (x - x') (y - y')]
  have hs : ‖chord ρ a x y - chord ρ a x' y'‖ ≤ (1:ℝ)/1024 * (2 * r) := by
    rw [chord, chord, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hr hu (norm_nonneg _) (by norm_num)
  linarith [dir_dist_le (chord_length hr ha hx hy) (chord ρ a x' y')]

/-- Contraction in the maximum of the three neighboring errors. -/
theorem Row.contract (D : Row E) {x' y' z' : E} {r : ℝ}
    (hr : |ρ| ≤ (1:ℝ)/1024) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (h₁ : ‖x - x'‖ ≤ r) (h₂ : ‖y - y'‖ ≤ r) (h₃ : ‖z - z'‖ ≤ r) :
    ‖D.update ρ x y z - D.update ρ x' y' z'‖ ≤ r/2 := by
  have h := D.no_cancellation hr hx hy hz
  have hl := chord_dir_dist hr D.leftLength hx hy h₁ h₂
  have hr' := chord_dir_dist hr D.rightLength hx hz h₁ h₃
  have hsum := add_dist_le (dir (chord ρ D.a x y)) (dir (chord ρ D.b x z))
    (dir (chord ρ D.a x' y')) (dir (chord ρ D.b x' z'))
  have hd := dir_dist_le (show (1:ℝ)/2 ≤ ‖dir (chord ρ D.a x y) +
    dir (chord ρ D.b x z)‖ by linarith)
    (dir (chord ρ D.a x' y') + dir (chord ρ D.b x' z'))
  unfold update
  linarith [show 0 ≤ r from (norm_nonneg _).trans h₁]

end Billiards.Optics
