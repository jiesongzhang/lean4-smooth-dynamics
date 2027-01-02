module

public import Billiards.Arithmetic
public import Billiards.OpticsPicard
public import Billiards.OpticsRationalField
public import Billiards.Precision

@[expose] public section
section





/-!
# Dyadic pairs and computable meshes

The supremum norm on pairs requires the same precision in each coordinate.
A mesh update can depend on the original discrete input, the index of
the current node and the current pair of dyadic values.
-/


namespace Billiards.Effective

abbrev GridPair := Number × Number

noncomputable def unpack (q : GridPair) : Billiards.Optics.Pair := (real q.1, real q.2)

def PairNames {X : Type} [Primcodable X] (u : X → Billiards.Optics.Pair) : Prop :=
  Names (fun x ↦ (u x).1) ∧ Names (fun x ↦ (u x).2)

theorem PairNames.program {X : Type} [Primcodable X] {u : X → Billiards.Optics.Pair}
    (h : PairNames u) :
    ∃ P : X × ℕ → GridPair, Computable P ∧ ∀ x n, ‖unpack (P (x,n)) - u x‖ ≤ step n := by
  obtain ⟨⟨P,hP,eP⟩,⟨Q,hQ,eQ⟩⟩ := h
  refine ⟨fun z ↦ (P z,Q z), hP.pair hQ, ?_⟩
  intro x n
  rw [Prod.norm_def, max_le_iff]
  exact ⟨eP x n, eQ x n⟩

theorem PairNames.of_program {X : Type} [Primcodable X] {u : X → Billiards.Optics.Pair}
    (P : X × ℕ → GridPair) (hp : Computable P)
    (he : ∀ x n, ‖unpack (P (x,n)) - u x‖ ≤ step n) : PairNames u := by
  simp only [Prod.norm_def, max_le_iff] at he
  exact ⟨⟨fun z ↦ (P z).1, Computable.fst.comp hp, fun x n ↦ (he x n).1⟩,
    ⟨fun z ↦ (P z).2, Computable.snd.comp hp, fun x n ↦ (he x n).2⟩⟩

def iteratePairs {X : Type} (start : X → GridPair) (next : X × ℕ × GridPair → GridPair)
    (x : X) : ℕ → GridPair
  | 0 => start x
  | i+1 => next (x,i,iteratePairs start next x i)

theorem iteratePairs_comp {X : Type} [Primcodable X] {start : X → GridPair}
    {next : X × ℕ × GridPair → GridPair} {n : X → ℕ}
    (h : Computable start) (k : Computable next) (l : Computable n) :
    Computable (fun x ↦ iteratePairs start next x (n x)) := by
  have update : Computable₂ (fun x : X ↦ fun v : ℕ × GridPair ↦ next (x,v)) :=
    k.to₂
  apply (Computable.nat_rec l h update).of_eq
  intro x
  induction n x with
  | zero => rfl
  | succ i ih => simp only [ih, iteratePairs]

end Billiards.Effective
end
section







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
  have hend : (((2:ℕ)^m):ℝ)*(t * step m) = t := by
    push_cast
    rw [mul_left_comm,step,mul_inv_cancel₀ (by positivity),mul_one]
  rw [hend] at he
  linarith [step_pos m]

end Billiards.Optics.Window
end
end
section





/-!
# Evaluation of a controlled field at a pair of named arguments

The grid procedure is required to be accurate only on the closed optical
box. We clip each dyadic input to the box by signed dyadic arithmetic.
This projection is nonexpanding, so the procedure also works at points
on the boundary without deciding whether a named real belongs to the box.
-/



noncomputable section
namespace Billiards.Optics

open Billiards.Effective

/-- One program for a family of slope fields, evaluated on the dyadic grid. -/
def GridField {X : Type} [Primcodable X] (F : X → Pair → Pair → Pair) : Prop :=
  ∃ P : (X × GridPair × GridPair) × ℕ → GridPair, Computable P ∧
    ∀ x a b n, box (unpack a) (unpack b) →
      ‖unpack (P ((x,a,b),n)) - F x (unpack a) (unpack b)‖ ≤ step n

namespace GridField

/-! ## Exact dyadic clipping -/

def positivePart (q : Number) : Number := (q.1 - q.2.1, 0, q.2.2)

def raiseTo (l q : Number) : Number :=
  Effective.add l (positivePart (Effective.add q (Effective.neg l)))

def interval (l u q : Number) : Number :=
  Effective.neg (raiseTo (Effective.neg u) (Effective.neg (raiseTo l q)))

def clip (c q : Number) : Number :=
  interval (Effective.add c (0,1,7)) (Effective.add c (1,0,7)) q

def grid (c q : GridPair) : GridPair := (clip c.1 q.1, clip c.2 q.2)

def centerCode : GridPair := ((0,1,0),(1,0,0))

def zeroCode : GridPair := ((0,0,0),(0,0,0))

theorem real_positivePart (q : Number) : real (positivePart q) = max 0 (real q) := by
  simp only [real, positivePart, Nat.cast_zero, sub_zero]
  rcases le_total q.2.1 q.1 with h | h
  · have hh : (q.2.1 : ℝ) ≤ q.1 := by exact_mod_cast h
    rw [Nat.cast_sub h]
    exact (max_eq_right (mul_nonneg (sub_nonneg.mpr hh)
      (by positivity : (0:ℝ) ≤ ((2:ℝ)^q.2.2)⁻¹))).symm
  · have hh : (q.1 : ℝ) ≤ q.2.1 := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul]
    exact (max_eq_left (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hh) (by positivity : (0:ℝ) ≤ ((2:ℝ)^q.2.2)⁻¹))).symm

theorem real_raiseTo (l q : Number) : real (raiseTo l q) = max (real l) (real q) := by
  rw [raiseTo, real_add, real_positivePart, real_add, real_neg]
  rcases le_total (real l) (real q) with h | h
  · rw [max_eq_right (by linarith : 0 ≤ real q + -real l), max_eq_right h]
    ring
  · rw [max_eq_left (by linarith : real q + -real l ≤ 0), add_zero, max_eq_left h]

theorem real_interval (l u q : Number) :
    real (interval l u q) = min (real u) (max (real l) (real q)) := by
  rw [interval, real_neg, real_raiseTo, real_neg, real_neg, real_raiseTo]
  rcases le_total (real u) (max (real l) (real q)) with h | h
  · rw [max_eq_left (neg_le_neg h), neg_neg, min_eq_left h]
  · rw [max_eq_right (neg_le_neg h), neg_neg, min_eq_right h]

section Computation

variable {Z : Type} [Primcodable Z] {q : Z → Number}

theorem neg_program (h : Computable q) : Computable (fun z => Effective.neg (q z)) :=
  (Computable.fst.comp (Computable.snd.comp h)).pair
    ((Computable.fst.comp h).pair (Computable.snd.comp (Computable.snd.comp h)))

theorem positive_program (h : Computable q) : Computable (fun z => positivePart (q z)) :=
  (Primrec.nat_sub.to_comp.comp (Computable.fst.comp h)
    (Computable.fst.comp (Computable.snd.comp h))).pair
    ((Computable.const 0).pair (Computable.snd.comp (Computable.snd.comp h)))

theorem raise_program (l : Number) (h : Computable q) : Computable (fun z => raiseTo l (q z)) :=
  add_comp (Computable.const l)
    (positive_program (add_comp h (Computable.const (Effective.neg l))))

theorem interval_program (l u : Number) (h : Computable q) :
    Computable (fun z => interval l u (q z)) :=
  neg_program (raise_program (Effective.neg u) (neg_program (raise_program l h)))

theorem clip_program (c : Number) (h : Computable q) :
    Computable (fun z => clip c (q z)) :=
  interval_program (Effective.add c (0,1,7)) (Effective.add c (1,0,7)) h

theorem grid_program (c : GridPair) {p : Z → GridPair} (h : Computable p) :
    Computable (fun z => grid c (p z)) :=
  (clip_program c.1 (Computable.fst.comp h)).pair
    (clip_program c.2 (Computable.snd.comp h))

end Computation

/-! ## The projection in the supremum norm -/

def restrictCoord (c x : ℝ) := min (c + 1/128) (max (c - 1/128) x)

def project (c x : Pair) : Pair := (restrictCoord c.1 x.1, restrictCoord c.2 x.2)

theorem real_clip (c q : Number) : real (clip c q) = restrictCoord (real c) (real q) := by
  have lo : real (0,1,7) = -((1:ℝ)/128) := by norm_num [real]
  have hi : real (1,0,7) = (1:ℝ)/128 := by norm_num [real]
  rw [clip, real_interval, real_add, real_add, hi, lo, restrictCoord, sub_eq_add_neg]

theorem unpack_grid (c q : GridPair) : unpack (grid c q) = project (unpack c) (unpack q) :=
  Prod.ext (real_clip c.1 q.1) (real_clip c.2 q.2)

theorem unpack_center (q : GridPair) : unpack (grid centerCode q) = project centers (unpack q) := by
  rw [unpack_grid, show unpack centerCode = centers by norm_num [centerCode, unpack, real, centers]]

theorem unpack_zero (q : GridPair) : unpack (grid zeroCode q) = project 0 (unpack q) := by
  have e : unpack zeroCode = (0 : Pair) := by
    apply Prod.ext <;> norm_num [zeroCode, unpack, real]
  rw [unpack_grid, e]

theorem restrictCoord_mem (c x : ℝ) : |restrictCoord c x - c| ≤ 1/128 := by
  have lower : c - 1/128 ≤ restrictCoord c x :=
    le_min (by linarith : c - 1/128 ≤ c + 1/128) (le_max_left _ x)
  have upper : restrictCoord c x ≤ c + 1/128 := min_le_left _ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem restrictCoord_fixed {c x : ℝ} (h : |x-c| ≤ 1/128) : restrictCoord c x = x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rw [restrictCoord, max_eq_right (by linarith : c - 1/128 ≤ x), min_eq_right (by linarith : x ≤ c + 1/128)]

theorem restrictCoord_upper (c : ℝ) {x y r : ℝ} (hr : 0 ≤ r) (h : x-y ≤ r) :
    restrictCoord c x - restrictCoord c y ≤ r := by
  rw [sub_le_iff_le_add]
  unfold restrictCoord
  rcases le_total (c + 1/128) (max (c - 1/128) y) with h' | h'
  · rw [min_eq_left h']
    exact (min_le_left _ _).trans (le_add_of_nonneg_left hr)
  · rw [min_eq_right h']
    refine (min_le_right _ _).trans (max_le ?_ ?_)
    · exact (le_max_left _ _).trans (le_add_of_nonneg_left hr)
    · linarith [le_max_right (c - 1/128) y]

theorem restrictCoord_near (c : ℝ) {x y r : ℝ} (h : |x-y| ≤ r) :
    |restrictCoord c x - restrictCoord c y| ≤ r := by
  have hr := (abs_nonneg _).trans h
  have a := restrictCoord_upper c hr ((le_abs_self (x-y)).trans h)
  have h' : |y-x| ≤ r := by rwa [abs_sub_comm]
  have b := restrictCoord_upper c hr ((le_abs_self (y-x)).trans h')
  exact abs_le.mpr ⟨by linarith, a⟩

theorem project_mem (c x : Pair) : ‖project c x - c‖ ≤ (1:ℝ)/128 := by
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  exact max_le (restrictCoord_mem c.1 x.1) (restrictCoord_mem c.2 x.2)

theorem project_fixed {c x : Pair} (h : ‖x - c‖ ≤ (1:ℝ)/128) : project c x = x := by
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff] at h
  exact Prod.ext (restrictCoord_fixed h.1) (restrictCoord_fixed h.2)

theorem project_near (c : Pair) {x y : Pair} {r : ℝ} (h : ‖x-y‖ ≤ r) :
    ‖project c x - project c y‖ ≤ r := by
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff] at h ⊢
  exact ⟨restrictCoord_near c.1 h.1, restrictCoord_near c.2 h.2⟩

theorem project_box (x y : Pair) : box (project centers x) (project 0 y) :=
  ⟨project_mem _ _, by simpa only [sub_zero] using project_mem 0 y⟩

theorem grid_box (a b : GridPair) : box (unpack (grid centerCode a)) (unpack (grid zeroCode b)) := by
  rw [unpack_center, unpack_zero]
  exact project_box _ _

/-! ## Six guard bits cover grid error and both argument errors -/

theorem estimate {G : Pair → Pair → Pair} (hc : Controlled G) (a b : Pair)
    (p q : GridPair) (z : Pair) (n : ℕ)
    (ha : ‖unpack p - a‖ ≤ step (6+n)) (hb : ‖unpack q - b‖ ≤ step (6+n))
    (hz : ‖z - G (unpack (grid centerCode p)) (unpack (grid zeroCode q))‖ ≤ step (6+n)) :
    ‖z - G (project centers a) (project 0 b)‖ ≤ step n := by
  rw [unpack_center, unpack_zero] at hz
  have hl := hc.lip _ _ _ _ (project_box (unpack p) (unpack q)) (project_box a b)
  have hd := (norm_sub_le_norm_sub_add_norm_sub z
    (G (project centers (unpack p)) (project 0 (unpack q)))
    (G (project centers a) (project 0 b))).trans (add_le_add hz hl)
  have he : (64:ℝ) * step (6+n) = step n := by
    simpa only [show (2:ℝ)^6 = 64 by norm_num] using lipschitz_budget 6 n
  linarith [project_near centers ha, project_near 0 hb, step_pos (6+n)]

variable {X : Type} [Primcodable X] {F : X → Pair → Pair → Pair}

/-- Lift a dyadic field program to named real arguments. The value off
the box is defined by first projecting to the box. -/
theorem lift (h : GridField F) (hc : ∀ x, Controlled (F x))
    {Y : Type} [Primcodable Y] {j : Y → X} (hj : Computable j)
    {a b : Y → Pair} (ha : PairNames a) (hb : PairNames b) :
    ∃ w : Y → Pair, PairNames w ∧ ∀ y, box (a y) (b y) → w y = F (j y) (a y) (b y) := by
  obtain ⟨P,hp,ep⟩ := h
  obtain ⟨A,hA,eA⟩ := ha.program
  obtain ⟨B,hB,eB⟩ := hb.program
  let w (y : Y) := F (j y) (project centers (a y)) (project 0 (b y))
  let m (z : Y × ℕ) := 6 + z.2
  let i (z : Y × ℕ) := (z.1, m z)
  let d (z : Y × ℕ) := ((j z.1, grid centerCode (A (i z)), grid zeroCode (B (i z))), m z)
  have hm : Computable m := Primrec.nat_add.to_comp.comp (Computable.const 6) Computable.snd
  have hi : Computable i := Computable.fst.pair hm
  have hd : Computable d :=
    ((hj.comp Computable.fst).pair ((grid_program centerCode (hA.comp hi)).pair
      (grid_program zeroCode (hB.comp hi)))).pair hm
  refine ⟨w, PairNames.of_program (fun z => P (d z)) (hp.comp hd) ?_, ?_⟩
  · intro y n
    exact estimate (hc (j y)) (a y) (b y) (A (y,6+n)) (B (y,6+n))
      (unpack (P (d (y,n)))) n (eA y (6+n)) (eB y (6+n))
      (ep (j y) _ _ (6+n) (grid_box (A (y,6+n)) (B (y,6+n))))
  · intro y hy
    have h₀ : ‖b y - 0‖ ≤ (1:ℝ)/128 := by rw [sub_zero]; exact hy.2
    unfold w
    rw [project_fixed hy.1, project_fixed h₀]

end GridField
end Billiards.Optics
end
end
section






/-!
# Uniform computation of the two graphs in the optical ODE

At precision n we use a mesh of 2^(n+16) subintervals. A single program
evaluates the whole numerical update, rounding the new position back to
a pair of dyadics at each step. This avoids an assumption that a program
for a separate Picard iterate is already available uniformly in the
iteration index. All window data, target parameters and fields may vary
with the discrete input.

The field input in this theorem is a uniform algorithm on a dyadic box.
The application to a specific slope field requires that algorithm.
-/


noncomputable section
namespace Billiards.Effective

variable {X Y : Type} [Primcodable X] [Primcodable Y] {a b : X → Optics.Pair}

theorem PairNames.pull (ha : PairNames a) {i : Y → X} (hi : Computable i) :
    PairNames (fun y ↦ a (i y)) := ⟨ha.1.reindex hi,ha.2.reindex hi⟩

theorem PairNames.plus (ha : PairNames a) (hb : PairNames b) :
    PairNames (fun x ↦ a x + b x) := ⟨ha.1.add hb.1,ha.2.add hb.2⟩

theorem PairNames.times (ha : PairNames a) (hb : PairNames b) :
    PairNames (fun x ↦ a x * b x) := ⟨ha.1.multiply hb.1,ha.2.multiply hb.2⟩

theorem PairNames.scale {t : X → ℝ} (ht : Names t) (ha : PairNames a) :
    PairNames (fun x ↦ t x • a x) := ⟨ht.multiply ha.1,ht.multiply ha.2⟩

theorem PairNames.from_grid {d : X → GridPair} (hd : Computable d) :
    PairNames (fun x ↦ unpack (d x)) :=
  ⟨Names.dyadic (Computable.fst.comp hd),Names.dyadic (Computable.snd.comp hd)⟩

theorem nat_names {k : X → ℕ} (h : Computable k) : Names (fun x ↦ (k x : ℝ)) := by
  have hs : Names (fun x ↦ real (k x,0,0)) :=
    Names.dyadic (h.pair (Computable.const ((0,0) : ℕ × ℕ)))
  simpa [real] using hs

theorem step_names {k : X → ℕ} (h : Computable k) : Names (fun x ↦ step (k x)) := by
  have hs : Names (fun x ↦ real (1,0,k x)) :=
    Names.dyadic ((Computable.const 1).pair ((Computable.const 0).pair h))
  simpa [real,step] using hs

end Billiards.Effective

namespace Billiards.Optics.Window
open Billiards.Effective Metric Set
variable {X : Type} [Primcodable X]

structure Numerical (v : X → Window) : Prop where
  offsets : PairNames (fun x ↦ (v x).a)
  widths : PairNames (fun x ↦ (v x).b)
  initial : PairNames (fun x ↦ (v x).x₀)

variable {v : X → Window} {F : X → Pair → Pair → Pair} {t : X → ℝ}
    {α : X → ℝ → Pair}

abbrev Request (I : Type) := (I × ℕ) × ℕ × GridPair

def resolution (z : X × ℕ) : ℕ := 16+z.2
def increment (t : X → ℝ) (z : X × ℕ) : ℝ := t z.1 * step (resolution z)
def timeAt (t : X → ℝ) (z : Request X) : ℝ := z.2.1 * increment t z.1

theorem resolution_comp : Computable (resolution (X := X)) :=
  Primrec.nat_add.to_comp.comp (Computable.const 16) Computable.snd

theorem increment_names (ht : Names t) : Names (increment t) :=
  (ht.reindex Computable.fst).multiply (step_names resolution_comp)

theorem timeAt_names (ht : Names t) : Names (timeAt t) :=
  (nat_names (Computable.fst.comp Computable.snd)).multiply
    ((increment_names ht).reindex Computable.fst)

theorem ordinate_names (hv : Numerical v) (ht : Names t) :
    PairNames (fun z : Request X ↦ (v z.1.1).height (timeAt t z)) := by
  have hi : Computable (fun z : Request X ↦ z.1.1) := Computable.fst.comp Computable.fst
  exact (hv.offsets.pull hi).plus (PairNames.scale (timeAt_names ht) (hv.widths.pull hi))

def update (v : X → Window) (F : X → Pair → Pair → Pair)
    (t : X → ℝ) (z : Request X) : Pair :=
  unpack z.2.2 + increment t z.1 •
    (v z.1.1).rhs (F z.1.1) (timeAt t z) (unpack z.2.2)

/-- Outside the box the program may return an arbitrary value. The
error proof shows that such a call never occurs during integration. -/
theorem update_program (hv : Numerical v) (ht : Names t)
    (hc : ∀ x, Controlled (F x)) (hf : GridField F) :
    ∃ P : Request X → GridPair, Computable P ∧
    ∀ z : Request X, box (unpack z.2.2) ((v z.1.1).height (timeAt t z)) →
      ‖unpack (P z) - update v F t z‖ ≤ step (2*resolution z.1) := by
  have hi : Computable (fun z : Request X ↦ z.1.1) := Computable.fst.comp Computable.fst
  have hx : PairNames (fun z : Request X ↦ unpack z.2.2) :=
    PairNames.from_grid (Computable.snd.comp Computable.snd)
  obtain ⟨w,hw,he⟩ := hf.lift hc hi hx (ordinate_names hv ht)
  have hu := hx.plus (PairNames.scale ((increment_names ht).reindex Computable.fst)
    ((hv.widths.pull hi).times hw))
  obtain ⟨P,hp,h⟩ := hu.program
  have hm : Computable (fun z : Request X ↦ 2*resolution z.1) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) (resolution_comp.comp Computable.fst)
  refine ⟨fun z ↦ P (z,2*resolution z.1),hp.comp (Computable.id.pair hm),?_⟩
  intro z hz
  have hh := h z (2*resolution z.1)
  rw [he z hz] at hh
  exact hh

theorem node_inside {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2) {m i : ℕ} (hi : i < 2^m) :
    (i:ℝ) * (t * step m) ∈ Icc (-2:ℝ) 2 := by
  have hb : (i:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast hi.le
  have hh := mul_le_mul_of_nonneg_right hb (step_pos m).le
  have hu : (2:ℝ)^m * step m = 1 := mul_inv_cancel₀ (by positivity)
  rw [hu] at hh
  apply abs_le.mp
  rw [mul_left_comm,abs_mul,abs_of_nonneg
    (mul_nonneg (Nat.cast_nonneg i) (step_pos m).le)]
  exact (mul_le_of_le_one_right (abs_nonneg _) hh).trans
    (abs_le.mpr (Ioo_subset_Icc_self ht))

theorem mesh_budget (n : ℕ) : 16 * step (16+n) ≤ step n :=
  (mul_le_mul_of_nonneg_right (by norm_num : (16:ℝ) ≤ 2^16)
    (step_pos _).le).trans_eq (lipschitz_budget 16 n)

set_option maxHeartbeats 500000 in
/-- Uniform evaluation, with the requested precision and the parameters
of the optical window both treated as inputs. -/
theorem solution_names (hv : Numerical v) (ht : Names t)
    (hb : ∀ x, t x ∈ Ioo (-2:ℝ) 2) (hc : ∀ x, Controlled (F x)) (hf : GridField F)
    (h : ∀ x, (v x).Solution (F x) (α x)) :
    PairNames (fun x ↦ α x (t x)) := by
  obtain ⟨P,hp,he⟩ := update_program hv ht hc hf
  obtain ⟨Q,hq,hd⟩ := hv.initial.program
  let start (z : X × ℕ) := Q (z.1,2*resolution z)
  have hs : Computable start := hq.comp (Computable.fst.pair
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) resolution_comp))
  have hn : Computable (fun z : X × ℕ ↦ 2^resolution z : X × ℕ → ℕ) :=
    Coding.Effective.twoPow resolution_comp
  refine PairNames.of_program _ (iteratePairs_comp hs hp hn) ?_
  intro x n
  let z := (x,n)
  let u (i : ℕ) := unpack (iteratePairs start P z i)
  have h₀ : ‖u 0 - (v x).x₀‖ ≤ step (2*resolution z) := hd x _
  have hm : 16 ≤ resolution z := Nat.le_add_right _ _
  refine le_trans (euler_error (hc x) (h x) (hb x) hm u h₀ ?_) (mesh_budget n)
  intro i hi hu
  exact he (z,i,iteratePairs start P z i) ((v x).in_box (node_inside (hb x) hi) hu)

end Billiards.Optics.Window

namespace Billiards.Optics.Rational
open Billiards.Effective Set

/-- The input of a rational optical sweep is fully discrete. -/
def asRat (d : Number) : ℚ := ((d.1:ℚ)-d.2.1) * ((2:ℚ)^d.2.2)⁻¹
def asVec (q : GridPair) : Vec := (asRat q.1,asRat q.2)

theorem pair_asVec (q : GridPair) : pair (asVec q) = unpack q := by
  ext <;> simp [pair,asVec,asRat,unpack,real]

variable {X : Type} [Primcodable X]

/-- A single numerical program for evaluating a rational recurrence
on a grid. This is an explicit additional computability hypothesis. -/
def SweepNames (S : X → ℕ → Vec → Vec → Vec) : Prop :=
  PairNames (fun z : (X × GridPair × GridPair) × ℕ ↦
    pair (S z.1.1 z.2 (asVec z.1.2.1) (asVec z.1.2.2)))

theorem SweepNames.grid {S : X → ℕ → Vec → Vec → Vec}
    {F : X → Pair → Pair → Pair} (h : SweepNames S)
    (hS : ∀ x a b, box (pair a) (pair b) → ∀ n,
      ‖F x (pair a) (pair b) - pair (S x n a b)‖ ≤ precision n) :
    GridField F := by
  obtain ⟨P,hp,he⟩ := PairNames.program h
  have hn : Computable (fun z : (X × GridPair × GridPair) × ℕ ↦ z.2+1) :=
    Computable.succ.comp Computable.snd
  refine ⟨fun z ↦ P ((z.1,z.2+1),z.2+1),hp.comp ((Computable.fst.pair hn).pair hn),?_⟩
  intro x a b n hb
  have hb' : box (pair (asVec a)) (pair (asVec b)) := by rwa [pair_asVec,pair_asVec]
  have hh := hS x _ _ hb' (n+1)
  rw [pair_asVec,pair_asVec,norm_sub_rev,precision,one_div] at hh
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (he ((x,a,b),n+1) (n+1)) hh).trans_eq (half_step n))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : Frame E) {r : ℚ} (hr : |(r:ℝ)| ≤ (1:ℝ)/1024)
    {v : X → Window} {t : X → ℝ} {α : X → ℝ → Pair}

theorem paired_solution {d : X → ℕ} (hs : SweepNames (fun x ↦ finite (d x) r))
    (hv : Window.Numerical v) (ht : Names t) (hb : ∀ x, t x ∈ Ioo (-2:ℝ) 2)
    (h : ∀ x, (v x).Solution (f.finiteField hr (d x)) (α x)) :
    PairNames (fun x ↦ α x (t x)) :=
  Window.solution_names hv ht hb (fun x ↦ f.finite_control hr (d x))
    (hs.grid (fun x _ _ hxy n ↦ finite_error f hxy hr (d x) n)) h

theorem reference_solution (hs : SweepNames (fun _ : X ↦ limit r))
    (hv : Window.Numerical v) (ht : Names t) (hb : ∀ x, t x ∈ Ioo (-2:ℝ) 2)
    (h : ∀ x, (v x).Solution (f.refField hr) (α x)) :
    PairNames (fun x ↦ α x (t x)) :=
  Window.solution_names hv ht hb (fun _ ↦ f.ref_control hr)
    (hs.grid (fun _ _ _ hxy n ↦ limit_error f hxy hr n)) h

end Billiards.Optics.Rational
end
end
