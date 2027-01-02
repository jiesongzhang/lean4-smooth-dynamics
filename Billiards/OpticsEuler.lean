module

public import Billiards.OpticsPicard
public import Billiards.Precision

@[expose] public section

/-!
# Perturbed Euler approximation in a normalized beam

At each step the slope may be evaluated at an approximate pair of
horizontal coordinates. We compare the exact path to the affine step
at that pair directly. The factor of 1/1024 in the field makes the
error recursion uniform over all windows and all optical depths.
-/

noncomputable section

open Set Metric Billiards.Effective

namespace Billiards.Optics.Window

variable {v : Window} {F : Pair → Pair → Pair} {α : ℝ → Pair}

theorem euler_motion (hF : Controlled F) (h : v.Solution F α)
    {s u : ℝ} (hs : s ∈ Ioo (-2:ℝ) 2) (hu : u ∈ Ioo (-2:ℝ) 2) :
    ‖α u - α s‖ ≤ (1:ℝ)/1024 * ‖u-s‖ :=
  (convex_Ioo (-2:ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (h.ode t ht).hasDerivWithinAt) (fun t _ => v.rhs_bound hF t (α t)) hs hu

theorem euler_inside (hF : Controlled F) (h : v.Solution F α)
    {s ε : ℝ} (hs : s ∈ Ioo (-2:ℝ) 2) (hε : ε ≤ 1/65536) {x : Pair}
    (hx : ‖x - α s‖ ≤ 4*ε) : x ∈ closedBall v.x₀ ((1:ℝ)/256) := by
  have hm := euler_motion hF h
    (show (0:ℝ) ∈ Ioo (-2:ℝ) 2 by constructor <;> norm_num) hs
  rw [h.initial,sub_zero,Real.norm_eq_abs] at hm
  rw [mem_closedBall,dist_eq_norm]
  linarith [norm_sub_le_norm_sub_add_norm_sub x (α s) v.x₀,(abs_lt.mpr hs).le]

theorem euler_slope (hF : Controlled F) (h : v.Solution F α)
    {s u ε : ℝ} (hs : s ∈ Ioo (-2:ℝ) 2) (hu : u ∈ Ioo (-2:ℝ) 2)
    (hd : ‖u-s‖ ≤ 2*ε) {x : Pair} (hb : x ∈ closedBall v.x₀ ((1:ℝ)/256))
    (hx : ‖x - α s‖ ≤ 4*ε) :
    ‖v.rhs F u (α u) - v.rhs F s x‖ ≤ ε := by
  have hz := hF.lip _ _ _ _ (h.range u hu) (v.in_box (Ioo_subset_Icc_self hs) hb)
  have hm := euler_motion hF h hs hu
  have ht := norm_sub_le_norm_sub_add_norm_sub (α u) (α s) x
  rw [norm_sub_rev (α s) x] at ht
  rw [rhs,rhs,← mul_sub]
  refine (norm_mul_le _ _).trans ((mul_le_mul v.widths hz (norm_nonneg _) (by norm_num)).trans ?_)
  linarith [v.height_diff u s,norm_nonneg (u-s)]

theorem euler_local (hF : Controlled F) (h : v.Solution F α)
    {s d ε : ℝ} (hs : s ∈ Ioo (-2:ℝ) 2) (ht : s+d ∈ Ioo (-2:ℝ) 2)
    (he : 0 < ε) (hd : ‖d‖ ≤ 2*ε) {x : Pair}
    (hb : x ∈ closedBall v.x₀ ((1:ℝ)/256)) (hx : ‖x - α s‖ ≤ 4*ε) :
    ‖α (s+d) - (α s + d • v.rhs F s x)‖ ≤ 2*ε^2 := by
  let q := v.rhs F s x
  let J := Ioo (-2:ℝ) 2 ∩ closedBall s (2*ε)
  have hJ : Convex ℝ J := (convex_Ioo (-2:ℝ) 2).inter (convex_closedBall s (2*ε))
  have ha : s ∈ J := ⟨hs,mem_closedBall_self (by positivity)⟩
  have hz : s+d ∈ J :=
    ⟨ht,by rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]; exact hd⟩
  have hf (u : ℝ) (hu : u ∈ J) : HasDerivAt (fun y => α y - y • q)
      (v.rhs F u (α u) - q) u := by
    have hv : HasDerivAt (fun y : ℝ => y • q) q u := by
      simpa using (hasDerivAt_id' u).smul_const q
    exact (h.ode u hu.1).sub hv
  have hg (u : ℝ) (hu : u ∈ J) : ‖v.rhs F u (α u)-q‖ ≤ ε := by
    have hd' := hu.2
    rw [mem_closedBall,dist_eq_norm] at hd'
    exact euler_slope hF h hs hu.1 hd' hb hx
  have hm := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hf u hu).hasDerivWithinAt) hg ha hz
  rw [add_sub_cancel_left] at hm
  change ‖α (s+d) - (α s + d • q)‖ ≤ _
  rw [show α (s+d) - (α s + d • q) = (α (s+d) - (s+d) • q) - (α s - s • q) by
    rw [add_smul]; abel]
  exact hm.trans ((mul_le_mul_of_nonneg_left hd he.le).trans_eq (by ring))

theorem euler_stability (hF : Controlled F) (h : v.Solution F α)
    {s d ε : ℝ} (hs : s ∈ Ioo (-2:ℝ) 2) (ht : s+d ∈ Ioo (-2:ℝ) 2)
    (he : 0 < ε) (hd : ‖d‖ ≤ 2*ε) {x y : Pair}
    (hb : x ∈ closedBall v.x₀ ((1:ℝ)/256)) (hx : ‖x - α s‖ ≤ 4*ε)
    (hy : ‖y - (x + d • v.rhs F s x)‖ ≤ ε^2) :
    ‖y - α (s+d)‖ ≤ ‖x - α s‖ + 3*ε^2 := by
  let q := d • v.rhs F s x
  have hz : ‖α (s+d) - (α s + q)‖ ≤ 2*ε^2 := euler_local hF h hs ht he hd hb hx
  have hu := norm_sub_le_norm_sub_add_norm_sub (x+q) (α s+q) (α (s+d))
  rw [add_sub_add_right_eq_sub,norm_sub_rev (α s+q) (α (s+d))] at hu
  change ‖y - (x+q)‖ ≤ ε^2 at hy
  linarith [norm_sub_le_norm_sub_add_norm_sub y (x+q) (α (s+d))]

set_option maxHeartbeats 400000 in
/-- The approximate states remain inside the optical box. The update
estimate therefore needs no hypothesis outside the region in which
the slope is Lipschitz. Negative terminal times use the same grid. -/
theorem euler_grid (hF : Controlled F) (h : v.Solution F α)
    {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2) {m : ℕ} (hm : 16 ≤ m) (x : ℕ → Pair)
    (h0 : ‖x 0 - v.x₀‖ ≤ step (2*m))
    (hs : ∀ i : ℕ, i < 2^m → x i ∈ closedBall v.x₀ ((1:ℝ)/256) →
      ‖x (i+1) - (x i + (t * step m) • v.rhs F ((i:ℝ)*(t * step m)) (x i))‖ ≤ step (2*m)) :
    ∀ i : ℕ, i ≤ 2^m →
      ‖x i - α ((i:ℝ)*(t * step m))‖ ≤ 4*step m ∧ x i ∈ closedBall v.x₀ ((1:ℝ)/256) := by
  let ε := step m
  let d := t * ε
  have hp : 0 < ε := step_pos m
  have hε : ε ≤ 1/65536 := by
    have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm
    rw [show (2:ℝ)^16 = 65536 by norm_num] at he
    rw [one_div]
    exact inv_anti₀ (by norm_num) he
  have hsquare : step (2*m) = ε^2 := by
    unfold ε step
    rw [Nat.mul_comm 2 m,pow_mul,inv_pow]
  have hunit : (2:ℝ)^m * ε = 1 :=
    mul_inv_cancel₀ (by positivity : (2:ℝ)^m ≠ 0)
  have hd : ‖d‖ ≤ 2*ε := by
    unfold d
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right (abs_lt.mpr ht).le hp.le
  have hu (i : ℕ) (hi : i ≤ 2^m) : (i:ℝ)*ε ≤ 1 := by
    have hc : (i:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast hi
    exact (mul_le_mul_of_nonneg_right hc hp.le).trans_eq hunit
  have time (i : ℕ) (hi : i ≤ 2^m) : (i:ℝ)*d ∈ Ioo (-2:ℝ) 2 := by
    apply abs_lt.mp
    rw [show (i:ℝ)*d = t*((i:ℝ)*ε) by unfold d; ring,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)*ε)]
    exact (mul_le_of_le_one_right (abs_nonneg t) (hu i hi)).trans_lt (abs_lt.mpr ht)
  have size (i : ℕ) (hi : i ≤ 2^m) : (1+3*(i:ℝ))*ε^2 ≤ 4*ε := by
    have ha := mul_le_mul_of_nonneg_right (hu i hi) hp.le
    have hb := mul_le_of_le_one_left hp.le (by linarith : ε ≤ 1)
    linarith only [ha,hb]
  have grid (i : ℕ) (hi : i ≤ 2^m) :
      ‖x i - α ((i:ℝ)*d)‖ ≤ (1+3*(i:ℝ))*ε^2 := by
    induction i with
    | zero =>
      rw [Nat.cast_zero,zero_mul,h.initial,mul_zero,add_zero,one_mul,← hsquare]
      exact h0
    | succ i ih =>
      have hi' : i < 2^m := by omega
      have hprev := ih hi'.le
      have herr := hprev.trans (size i hi'.le)
      have hb := euler_inside hF h (time i hi'.le) hε herr
      have hinc := hs i hi' hb
      rw [hsquare] at hinc
      have hnext := time i.succ hi
      rw [Nat.cast_succ,add_mul,one_mul] at hnext
      have hk := euler_stability hF h (time i hi'.le) hnext hp hd hb herr hinc
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [hk,hprev]
  intro i hi
  have herr := (grid i hi).trans (size i hi)
  exact ⟨herr,euler_inside hF h (time i hi) hε herr⟩

/-- Quantitative convergence with perturbed initial condition and
perturbed updates, uniformly over the circular chain length. -/
theorem euler_error (hF : Controlled F) (h : v.Solution F α)
    {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2) {m : ℕ} (hm : 16 ≤ m) (x : ℕ → Pair)
    (h0 : ‖x 0 - v.x₀‖ ≤ step (2*m))
    (hs : ∀ i : ℕ, i < 2^m → x i ∈ closedBall v.x₀ ((1:ℝ)/256) →
      ‖x (i+1) - (x i + (t * step m) • v.rhs F ((i:ℝ)*(t * step m)) (x i))‖ ≤ step (2*m)) :
    ‖x (2^m) - α t‖ ≤ 16 * step m := by
  have he := (euler_grid hF h ht hm x h0 hs (2^m) le_rfl).1
  push_cast at he
  have hend : (2:ℝ)^m*(t * step m) = t := by
    rw [mul_left_comm,step,mul_inv_cancel₀ (by positivity),mul_one]
  rw [hend] at he
  linarith [step_pos m]

end Billiards.Optics.Window
