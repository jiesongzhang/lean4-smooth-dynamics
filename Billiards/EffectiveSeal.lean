module

public import Billiards.Brackets
public import Billiards.Cutoff
public import Billiards.Differences
public import Billiards.EffectiveRadial
public import Billiards.EffectiveWeights
public import Billiards.ExtendWall
public import Billiards.FiniteSum
public import Billiards.OpticsGevreyDensity
public import Billiards.OpticsGevreyFormula
public import Billiards.OpticsGevreyMaximum
public import Billiards.OpticsGevreyOval
public import Billiards.Oracle
public import Billiards.PeriodicWeights
public import Billiards.Precision
public import Billiards.Products
public import Billiards.Roots
public import Billiards.Rounding
public import Billiards.Walls

@[expose] public section

section
/-!
# Error bounds for the repeated-squaring algorithm on the unit circle

The normalized initial angle is approximated by a first-order polynomial.
Each squaring loses at most a factor of three while the error is at most
one. Every three halvings therefore gain at least one bit of precision.
-/

namespace Billiards.Effective

def size (d : Number) : ℕ := d.1 + d.2.1
def rounds (d : Number) (n : ℕ) : ℕ := 3 * (2*size d + n)

theorem size_bound (d : Number) : |real d| ≤ 2^(size d) := by
  have hh : |(d.1:ℝ) - d.2.1| ≤ size d := by
    rw [abs_le,size,Nat.cast_add]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) d.1,Nat.cast_nonneg (α := ℝ) d.2.1]
  have hp : ((2:ℝ)^d.2.2)⁻¹ ≤ 1 :=
    (inv_le_one₀ (by positivity)).mpr (one_le_pow₀ (by norm_num))
  rw [real,abs_mul,abs_of_pos (by positivity : 0 < ((2:ℝ)^d.2.2)⁻¹)]
  refine (mul_le_of_le_one_right (abs_nonneg _) hp).trans (hh.trans ?_)
  exact_mod_cast (Nat.lt_two_pow_self (n := size d)).le

theorem round_budget (d : Number) (n : ℕ) :
    (3:ℝ)^(rounds d n) * |real d * step (rounds d n)|^2 ≤ step n := by
  let k := 2*size d + n
  have he : (3:ℝ)^(3*k) * (step (3*k))^2 ≤ step k := by
    rw [step,step,pow_mul (3:ℝ),pow_mul (2:ℝ) 3,← inv_pow,
      ← pow_mul ((2:ℝ)^3)⁻¹ k 2,Nat.mul_comm k 2,
      pow_mul ((2:ℝ)^3)⁻¹ 2 k,← mul_pow,← inv_pow (2:ℝ) k]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) k
  have hh : |real d|^2 ≤ 2^(2*size d) := by
    rw [Nat.mul_comm 2,pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (size_bound _) _
  rw [abs_mul,abs_of_pos (step_pos _),mul_pow,mul_left_comm]
  exact (mul_le_mul hh he (by positivity) (by positivity)).trans_eq
    (lipschitz_budget (2*size d) n)

end Billiards.Effective
end

section
/-! # The error after repeated squaring of a complex phase -/

namespace Billiards.Effective
open Complex

theorem single_square {z w : ℂ} (hw : ‖w‖ = 1) (he : ‖z-w‖ ≤ 1) :
    ‖z^2-w^2‖ ≤ 3*‖z-w‖ := by
  have hz : ‖z‖ ≤ 2 := by
    have hh := norm_sub_le_norm_sub_add_norm_sub z w 0
    rw [sub_zero,sub_zero,hw] at hh
    linarith
  rw [sq_sub_sq,norm_mul]
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _)

theorem repeated_square {z w : ℂ} (hw : ‖w‖ = 1) {ε : ℝ} (h : ‖z-w‖ ≤ ε) (m : ℕ)
    (he : 3^m * ε ≤ 1) :
    ‖z^(2^m:ℕ)-w^(2^m:ℕ)‖ ≤ 3^m * ε := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have hh : 3^m * ε ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
        (Nat.le_succ _)) ((norm_nonneg _).trans h)).trans he
    rw [pow_succ (2:ℕ),pow_mul,pow_mul]
    refine (single_square (by rw [norm_pow,hw,one_pow]) ((ih hh).trans hh)).trans ?_
    rw [pow_succ' (3:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih hh) (by norm_num)

theorem short_angle (d : Number) (n : ℕ) :
    let m := rounds d n
    let x := real d * step m
    ‖(1 + x * I)^(2^m:ℕ) - exp (real d * I)‖ ≤ step n := by
  intro m x
  have hh : (3:ℝ)^m * |x|^2 ≤ step n := round_budget d n
  have hn : step n ≤ 1 := (inv_le_one₀ (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hx : |x| ≤ 1 := by
    have ht := (le_mul_of_one_le_left (sq_nonneg |x|)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := m))).trans (hh.trans hn)
    nlinarith
  have he : ‖1 + x * I - exp (x*I)‖ ≤ |x|^2 := by
    rw [norm_sub_rev,← sub_sub]
    have hnorm : ‖(x:ℂ)*I‖ = |x| := by rw [norm_mul,norm_real,norm_I,mul_one,Real.norm_eq_abs]
    rw [← hnorm]
    exact Complex.norm_exp_sub_one_sub_id_le (hnorm.trans_le hx)
  have hu : exp (x*I)^(2^m:ℕ) = exp (real d * I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    change (↑(2^m : ℕ) : ℂ) * (↑(real d * step m) * I) = _
    rw [← mul_assoc,← Complex.ofReal_natCast,← Complex.ofReal_mul]
    have h₁ : (↑(2^m : ℕ) : ℝ) * (real d * step m) = real d := by
      rw [step]
      push_cast
      field_simp
    rw [h₁]
  have hmid := repeated_square (norm_exp_ofReal_mul_I x) he m (hh.trans hn)
  rw [hu] at hmid
  exact hmid.trans hh

end Billiards.Effective
end

section
/-!
# Uniform dyadic sampling of sine and cosine

All intermediate operations on the two components are exact. No
trigonometric function is used as a primitive in the program.
-/

namespace Billiards.Effective

abbrev Pair := Number × Number

def square (v : Pair) : Pair :=
  (add (mul v.1 v.1) (neg (mul v.2 v.2)),add (mul v.1 v.2) (mul v.1 v.2))

def seed (d : Number) (m : ℕ) : Pair := ((1,0,0),mul d (1,0,m))

def angle (z : Number × ℕ) : Pair :=
  square^[rounds z.1 z.2] (seed z.1 (rounds z.1 z.2))

theorem square_comp : Computable square := by
  have h₁ : Computable (@Prod.fst Number Number) := Computable.fst
  have h₂ : Computable (@Prod.snd Number Number) := Computable.snd
  have hn : Computable neg := (Computable.fst.comp Computable.snd).pair
    (Computable.fst.pair (Computable.snd.comp Computable.snd))
  exact (add_comp (mul_comp h₁ h₁) (hn.comp (mul_comp h₂ h₂))).pair
    (add_comp (mul_comp h₁ h₂) (mul_comp h₁ h₂))

theorem angle_comp : Computable angle := by
  have hm := Primrec.nat_mul.to_comp
  have ha := Primrec.nat_add.to_comp
  have hs : Computable (fun d : Number ↦ size d) :=
    ha.comp Computable.fst (Computable.fst.comp Computable.snd)
  have hr : Computable (fun z : Number × ℕ ↦ rounds z.1 z.2) :=
    hm.comp (Computable.const 3)
      (ha.comp (hm.comp (Computable.const 2) (hs.comp Computable.fst)) Computable.snd)
  have h₀ : Computable (fun z : Number × ℕ ↦ seed z.1 (rounds z.1 z.2)) :=
    (Computable.const ((1,0,0) : Number)).pair
      (mul_comp Computable.fst ((Computable.const 1).pair ((Computable.const 0).pair hr)))
  have h : Computable₂ (fun _ : Number × ℕ ↦ fun v : ℕ × Pair ↦ square v.2) :=
    (square_comp.comp (Computable.snd.comp Computable.snd)).to₂
  apply (Computable.nat_rec hr h₀ h).of_eq
  intro z
  unfold angle
  generalize seed z.1 (rounds z.1 z.2) = v
  induction rounds z.1 z.2 with
  | zero => rfl
  | succ n ih =>
    simp only [ih,Function.iterate_succ_apply']
    <;> rfl

noncomputable def complex (v : Pair) : ℂ := ↑(real v.1) + ↑(real v.2) * Complex.I

theorem complex_square (v : Pair) : complex (square v) = complex v ^ 2 := by
  simp only [complex,square,real_add,real_neg,real_mul,Complex.ofReal_add,Complex.ofReal_neg,
    Complex.ofReal_mul]
  rw [add_sq,mul_pow,Complex.I_sq]
  ring

theorem complex_seed (d : Number) (m : ℕ) :
    complex (seed d m) = 1 + ↑(real d * step m) * Complex.I := by
  simp only [complex,seed,real_mul]
  simp [real,step]

theorem complex_iterate (v : Pair) (m : ℕ) :
    complex (square^[m] v) = complex v ^ (2^m : ℕ) := by
  induction m with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply',complex_square,ih,pow_succ,pow_mul]

theorem angle_error (d : Number) (n : ℕ) :
    ‖complex (angle (d,n)) - Complex.exp (real d * Complex.I)‖ ≤ step n := by
  rw [angle,complex_iterate,complex_seed]
  exact short_angle d n

theorem samples_cos : Sampled Real.cos := by
  refine ⟨fun z ↦ (angle z).1,Computable.fst.comp angle_comp,?_⟩
  intro d n
  have h := (Complex.abs_re_le_norm _).trans (angle_error d n)
  rw [Complex.sub_re,Complex.exp_ofReal_mul_I_re] at h
  simpa [complex,Real.norm_eq_abs] using h

theorem samples_sin : Sampled Real.sin := by
  refine ⟨fun z ↦ (angle z).2,Computable.snd.comp angle_comp,?_⟩
  intro d n
  have h := (Complex.abs_im_le_norm _).trans (angle_error d n)
  rw [Complex.sub_im,Complex.exp_ofReal_mul_I_im] at h
  simpa [complex,Real.norm_eq_abs] using h

end Billiards.Effective
end

section
/-!
# A numerical criterion for a computable periodic parametrization

A single value sampler for the polar defining function suffices when
the two coordinate functions have Gevrey bounds. The radius itself is
found by a search through strict inequalities. It need not be supplied
by a program.
-/

noncomputable section
namespace Billiards.Polar
open Optics Rounding Effective
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {f : Frame E} {r : ℝ → ℝ}

def NamedCurve (f : Frame E) (γ : ℝ → E) : Prop :=
  SmoothName (X f ∘ γ) ∧ SmoothName (Y f ∘ γ)

theorem samples_xy (h : Positive F) (h₀ : F 0 < 1)
    (hc : IsCompact (domain F)) (hs : PolarSamples f F)
    (hp : ∀ t, 0 < r t) (he : ∀ t, F (curve f r t) = 1) :
    Sampled (X f ∘ curve f r) ∧ Sampled (Y f ∘ curve f r) := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
  have hr : Names (fun d : Number ↦ r (real d)) := radius_sampled h h₀ hs hp he
  have hb (d : Number) : ‖r (real d)‖ ≤ max B 1 := by
    have ht : ‖curve f r (real d)‖ ≤ B := hB _ (he _).le
    rw [curve,norm_smul,unit_direction,mul_one] at ht
    exact ht.trans (le_max_left _ _)
  have h₁ : Names (fun d : Number ↦ Real.cos (real d)) := samples_cos
  have h₂ : Names (fun d : Number ↦ Real.sin (real d)) := samples_sin
  have hx : X f ∘ curve f r = fun t ↦ r t * Real.cos t := by
    funext t
    rw [Function.comp_apply,curve,X,real_inner_smul_left,direction,f.coord_h]
  have hy : Y f ∘ curve f r = fun t ↦ r t * Real.sin t := by
    funext t
    rw [Function.comp_apply,curve,Y,real_inner_smul_left,direction,f.coord_v]
  rw [hx,hy]
  exact ⟨hr.product h₁ hb (fun _ ↦ by
      rw [Real.norm_eq_abs]; exact (Real.abs_cos_le_one _).trans (le_max_right _ _)),
    hr.product h₂ hb (fun _ ↦ by
      rw [Real.norm_eq_abs]; exact (Real.abs_sin_le_one _).trans (le_max_right _ _))⟩

theorem named_curve (h : Positive F) (h₀ : F 0 < 1)
    (hc : IsCompact (domain F)) (hs : PolarSamples f F)
    (hp : ∀ t, 0 < r t) (he : ∀ t, F (curve f r t) = 1)
    (ht : Function.Periodic (curve f r) (2*Real.pi))
    (hx : Gevrey.Global (X f ∘ curve f r)) (hy : Gevrey.Global (Y f ∘ curve f r)) :
    NamedCurve f (curve f r) := by
  obtain ⟨sx,sy⟩ := samples_xy h h₀ hc hs hp he
  have hn : 0 < 2*Real.pi := by positivity
  exact ⟨Gevrey.periodic_evaluation hn (fun t ↦ congrArg (X f) (ht t)) hx sx,
    Gevrey.periodic_evaluation hn (fun t ↦ congrArg (Y f) (ht t)) hy sy⟩

end Billiards.Polar
end
end

section
/-!
# Arithmetic on names without a prescribed compact range

One coarse sample suffices to compute the precision loss in a product.
It also gives a uniform procedure on families that have no global bound.
-/

namespace Billiards.Effective
variable {X : Type} [Primcodable X] {f g : X → ℝ}

theorem size_comp : Computable size :=
  Primrec.nat_add.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd)

theorem Names.bounded (h : Names f) :
    ∃ b : X → ℕ, Computable b ∧ ∀ x, ‖f x‖ ≤ (2:ℝ)^(b x) := by
  obtain ⟨P,hp,he⟩ := h
  have hc : Computable (fun x ↦ P (x,0)) := hp.comp (Computable.id.pair (Computable.const 0))
  refine ⟨fun x ↦ size (P (x,0)) + 1,Computable.succ.comp (size_comp.comp hc),?_⟩
  intro x
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (f x) (real (P (x,0))) 0
  rw [sub_zero,sub_zero,norm_sub_rev (f x),Real.norm_eq_abs (real _)] at h₁
  have h₂ := he x 0
  rw [step,pow_zero,inv_one] at h₂
  rw [pow_succ]
  have h₃ : (1:ℝ) ≤ 2^size (P (x,0)) := one_le_pow₀ (by norm_num)
  linarith [size_bound (P (x,0))]

theorem Names.multiply (hf : Names f) (hg : Names g) :
    Names (fun x ↦ f x * g x) := by
  obtain ⟨a,ha,ha'⟩ := hf.bounded
  obtain ⟨b,hb,hb'⟩ := hg.bounded
  obtain ⟨P,hP,hp⟩ := hf
  obtain ⟨Q,hQ,hq⟩ := hg
  let m (x : X) := a x + b x + 2
  have hm : Computable m := Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp ha hb) (Computable.const 2)
  let u (z : X × ℕ) := (z.1,m z.1+z.2)
  have hu : Computable u := Computable.fst.pair
    (Primrec.nat_add.to_comp.comp (hm.comp Computable.fst) Computable.snd)
  refine ⟨fun z ↦ mul (P (u z)) (Q (u z)),mul_comp (hP.comp hu) (hQ.comp hu),?_⟩
  intro x n
  let C := (2:ℝ)^(a x + b x)
  have h₁ : ‖f x‖ ≤ C := (ha' x).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h₂ : ‖g x‖ ≤ C := (hb' x).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h₃ : 2*C+1 ≤ 2^m x := by
    have hc : 1 ≤ C := one_le_pow₀ (by norm_num)
    rw [show m x = a x + b x + 2 from rfl,pow_add]
    change 2*C+1 ≤ C*2^2
    linarith
  have he : step (m x+n) ≤ 1 :=
    (inv_le_one₀ (by positivity : (0:ℝ) < 2^(m x+n))).mpr (one_le_pow₀ (by norm_num))
  rw [real_mul]
  exact (product_error h₁ h₂ (hp x (m x+n)) (hq x (m x+n)) he).trans
    ((mul_le_mul_of_nonneg_right h₃ (step_pos _).le).trans_eq (lipschitz_budget (m x) n))

theorem Names.one : Names (fun _ : X ↦ (1:ℝ)) := by
  have hh : Names (fun _ : X ↦ real (1,0,0)) := Names.dyadic (Computable.const _)
  simpa [real] using hh

theorem Names.diagonal {u : X × ℕ → ℝ} (h : Names u)
    (ha : ∀ x n, ‖u (x,n) - f x‖ ≤ step n) : Names f := by
  obtain ⟨P,hP,hp⟩ := h
  have hn : Computable (fun z : X × ℕ ↦ z.2+1) := Computable.succ.comp Computable.snd
  refine ⟨fun z ↦ P ((z.1,z.2+1),z.2+1),hP.comp ((Computable.fst.pair hn).pair hn),?_⟩
  intro x n
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (hp (x,n+1) (n+1)) (ha x (n+1))).trans_eq (half_step n))

end Billiards.Effective

/-!
## Exponentiation on the negative real half-line by repeated squaring

A nonpositive input ensures that every exact intermediate exponential
lies in the unit interval.
-/

namespace Billiards.Effective

def powerTable (x : Number) (k : ℕ) := (fun v : Number ↦ mul v v)^[k] x

def decay (x : Number) (n : ℕ) :=
  let m := rounds x n
  powerTable (add (1,0,0) (mul x (1,0,m))) m

theorem powerTable_real (x : Number) (k : ℕ) :
    real (powerTable x k) = real x ^ (2^k : ℕ) := by
  induction k with
  | zero => simp [powerTable]
  | succ k ih =>
    rw [show powerTable x (k+1) = mul (powerTable x k) (powerTable x k) from
      Function.iterate_succ_apply' _ _ _,real_mul,ih,pow_succ,pow_mul,pow_two]

variable {X : Type} [Primcodable X] {d : X → Number} {n : X → ℕ}

theorem powerTable_comp (hd : Computable d) (hn : Computable n) :
    Computable (fun z ↦ powerTable (d z) (n z)) := by
  have h : Computable₂ (fun _ : X ↦ fun v : ℕ × Number ↦ mul v.2 v.2) :=
    (mul_comp (Computable.snd.comp Computable.snd)
      (Computable.snd.comp Computable.snd)).to₂
  apply (Computable.nat_rec hn hd h).of_eq
  intro z
  induction n z with
  | zero => rfl
  | succ k ih =>
    simp only [ih,powerTable,Function.iterate_succ_apply']

theorem decay_comp (hd : Computable d) (hn : Computable n) :
    Computable (fun z ↦ decay (d z) (n z)) := by
  have hm := Primrec.nat_mul.to_comp
  have ha := Primrec.nat_add.to_comp
  have hs : Computable (fun z ↦ size (d z)) :=
    ha.comp (Computable.fst.comp hd) (Computable.fst.comp (Computable.snd.comp hd))
  have hr : Computable (fun z ↦ rounds (d z) (n z)) :=
    hm.comp (Computable.const 3)
      (ha.comp (hm.comp (Computable.const 2) hs) hn)
  exact powerTable_comp (add_comp (Computable.const _)
    (mul_comp hd ((Computable.const 1).pair ((Computable.const 0).pair hr)))) hr

theorem power_error {z w ε : ℝ} (hw : |w| ≤ 1) (h : |z-w| ≤ ε) (m : ℕ)
    (he : 3^m * ε ≤ 1) :
    |z^(2^m:ℕ)-w^(2^m:ℕ)| ≤ 3^m * ε := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have hh : 3^m * ε ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
        (Nat.le_succ _)) ((abs_nonneg _).trans h)).trans he
    have hk : |w^(2^m:ℕ)| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hw
    have hz : |z^(2^m:ℕ)| ≤ 2 := by
      have hp := abs_add_le (z^(2^m:ℕ)-w^(2^m:ℕ)) (w^(2^m:ℕ))
      rw [sub_add_cancel] at hp
      linarith [ih hh]
    rw [pow_succ (2:ℕ),pow_mul,pow_mul,sq_sub_sq,abs_mul,pow_succ' (3:ℝ),mul_assoc]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) (ih hh)
      (abs_nonneg _) (by norm_num)

theorem decay_error (d : Number) (n : ℕ) (hd : real d ≤ 0) :
    ‖real (decay d n) - Real.exp (real d)‖ ≤ step n := by
  let m := rounds d n
  let x := real d * step m
  have hx : x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd (step_pos _).le
  have hh : (3:ℝ)^m * |x|^2 ≤ step n := round_budget d n
  have hn : step n ≤ 1 := (inv_le_one₀ (by positivity : (0:ℝ) < 2^n)).mpr
    (one_le_pow₀ (by norm_num))
  have hb : ‖x‖ ≤ 1 := by
    have ht := (le_mul_of_one_le_left (sq_nonneg |x|)
      (show 1 ≤ (3:ℝ)^m from one_le_pow₀ (by norm_num))).trans (hh.trans hn)
    rw [Real.norm_eq_abs]
    nlinarith
  have he : |1+x-Real.exp x| ≤ |x|^2 := by
    rw [← Real.norm_eq_abs,norm_sub_rev,← sub_sub,← Real.norm_eq_abs]
    exact Real.norm_exp_sub_one_sub_id_le hb
  have hw : |Real.exp x| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact hx
  have hu : Real.exp x^(2^m:ℕ) = Real.exp (real d) := by
    rw [← Real.exp_nat_mul]
    congr 1
    unfold x step
    push_cast
    field_simp
  have hm := power_error hw he m (hh.trans hn)
  rw [hu] at hm
  unfold decay
  dsimp only
  rw [powerTable_real,real_add,real_mul,
    show real (1,0,0) = 1 by simp [real],
    show real (1,0,rounds d n) = step (rounds d n) by simp [real,step],Real.norm_eq_abs]
  exact hm.trans hh

end Billiards.Effective
end

section
/-! # Inverting a strictly positive real family by certified search -/

namespace Billiards.Effective

variable {X : Type} [Primcodable X] {f : X → ℝ}

theorem Names.inverse (h : Names f) (hp : ∀ x, 0 < f x) :
    Names (fun x ↦ (f x)⁻¹) := by
  have hn : Names (fun z : X × Number ↦ real z.2) := Names.dyadic Computable.snd
  have hg : Names (fun z : X × Number ↦ real z.2 * f z.1) :=
    hn.multiply (h.reindex Computable.fst)
  refine crossing (fun x ↦ inv_pos.mpr (hp x)) (fun x t ↦ t * f x) ?_ ?_ hg
  · intro x t _
    rw [← one_div,lt_div_iff₀ (hp x)]
  · intro x t _
    rw [← one_div,div_lt_iff₀ (hp x)]

theorem Names.quotient (h : Names f) {g : X → ℝ} (hg : Names g) (hp : ∀ x, 0 < g x) :
    Names (fun x ↦ f x / g x) := by
  simpa only [div_eq_mul_inv] using h.multiply (hg.inverse hp)

end Billiards.Effective

/-!
# Exponentials and reciprocals in the smooth cutoff

A directed perturbation of the input avoids a decision about the sign
of an unknown real. General exponentials are quotients of two negative
exponentials, using the same computable translation for both.
-/

namespace Billiards.Effective
open Rounding

theorem exp_loss {x y : ℝ} (h : x ≤ y) (hy : y ≤ 0) :
    ‖Real.exp x - Real.exp y‖ ≤ y-x := by
  rcases h.eq_or_lt with rfl|hlt
  · simp
  obtain ⟨u,hu,he⟩ := variation Real.hasDerivAt_exp hlt
  rw [Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg
    (sub_nonneg.mpr (Real.exp_le_exp.mpr hlt.le)),he]
  exact mul_le_of_le_one_left (sub_nonneg.mpr hlt.le)
    (Real.exp_le_one_iff.mpr (hu.2.le.trans hy))

variable {X : Type} [Primcodable X] {f : X → ℝ}

theorem Names.decay (h : Names f) (hf : ∀ x, f x ≤ 0) :
    Names (fun x ↦ Real.exp (f x)) := by
  obtain ⟨P,hp,he⟩ := h
  let m (z : X × ℕ) := z.2+1+1
  let d (z : X × ℕ) := Effective.add (P (z.1,m z)) (0,1,m z)
  have hs : Computable (fun z : X × ℕ ↦ z.2+1) := Computable.succ.comp Computable.snd
  have hm : Computable m := Computable.succ.comp hs
  have hd : Computable d := add_comp (hp.comp (Computable.fst.pair hm))
    ((Computable.const 0).pair ((Computable.const 1).pair hm))
  refine ⟨fun z ↦ Effective.decay (d z) (z.2+1),decay_comp hd hs,?_⟩
  intro x n
  have ha := he x (n+1+1)
  rw [Real.norm_eq_abs,abs_le] at ha
  have hh : real (d (x,n)) = real (P (x,n+1+1)) - step (n+1+1) := by
    unfold d m
    dsimp only
    rw [real_add,show real (0,1,n+1+1) = -step (n+1+1) by simp [real,step],sub_eq_add_neg]
  have hu : real (d (x,n)) ≤ f x := by linarith [ha.2]
  have hl : f x - real (d (x,n)) ≤ step (n+1) := by linarith [ha.1,half_step (n+1)]
  have h₁ := decay_error _ (n+1) (hu.trans (hf x))
  have h₂ := (exp_loss hu (hf x)).trans hl
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ h₂).trans_eq (half_step n))

theorem Names.exponential (h : Names f) : Names (fun z ↦ Real.exp (f z)) := by
  let g (x : X) := f x * f x + 1
  have hg : Names g := (h.multiply h).add Names.one
  have h₁ := (h.sub hg).decay (fun x ↦ show f x-g x ≤ 0 by
    unfold g; nlinarith [sq_nonneg (f x-1/2)])
  have h₂ := hg.neg.decay (fun x ↦ show -g x ≤ 0 by
    unfold g; nlinarith [sq_nonneg (f x)])
  have hh := h₁.quotient h₂ (fun _ ↦ Real.exp_pos _)
  have he (x : X) : Real.exp (f x-g x) / Real.exp (-g x) = Real.exp (f x) := by
    rw [← Real.exp_sub,sub_neg_eq_add,sub_add_cancel]
  simpa only [he] using hh

end Billiards.Effective

/-!
## Evaluating the flat kernel on a dyadic grid

The comparison against zero in this file is performed on the two
integer numerators of a dyadic number.
-/

namespace Billiards.Effective
open Optics.Gevrey

variable {X : Type} [Primcodable X] {f g : X → ℝ}

theorem Names.select {t : X → Bool} (ht : Computable t) (h : Names f) (k : Names g) :
    Names (fun x ↦ if t x then f x else g x) := by
  obtain ⟨P,hP,hp⟩ := h
  obtain ⟨Q,hQ,hq⟩ := k
  refine ⟨fun z ↦ cond (t z.1) (P z) (Q z),Computable.cond (ht.comp Computable.fst) hP hQ,?_⟩
  intro x n
  cases he : t x
  · simpa [he] using hq x n
  · simpa [he] using hp x n

theorem germ_sampled : Sampled germ := by
  let g (d : Number) := if isPositive d then real d else 1
  have hd : Names real := Names.dyadic Computable.id
  have hg : Names g := Names.select isPositive_comp hd Names.one
  have hp (d : Number) : 0 < g d := by
    unfold g
    split
    · exact (isPositive_iff _).mp (by assumption)
    · exact zero_lt_one
  have h := (hg.inverse hp).exponential.neg.exponential
  have hz : Names (fun _ : Number ↦ (0:ℝ)) := by
    have hs : Names (fun _ : Number ↦ real (0,0,0)) := Names.dyadic (Computable.const _)
    simpa [real] using hs
  have he : (fun d ↦ germ (real d)) =
      (fun d ↦ if isPositive d then Real.exp (-Real.exp (g d)⁻¹) else 0) := by
    funext d
    by_cases hk : 0 < real d <;> simp [germ,g,isPositive_iff,hk]
  change Names (fun d ↦ germ (real d))
  rw [he]
  exact Names.select isPositive_comp h hz

theorem neg_comp : Computable neg := (Computable.fst.comp Computable.snd).pair
  (Computable.fst.pair (Computable.snd.comp Computable.snd))

theorem density_sampled : Sampled density := by
  have h : Names (fun d ↦ germ (real d)) := germ_sampled
  have hx : Names (fun d ↦ germ (1-real d)) := by
    have hh := h.reindex (add_comp (Computable.const ((1,0,0) : Number)) neg_comp)
    simpa only [real_add,real_neg,show real (1,0,0) = 1 by simp [real],sub_eq_add_neg] using hh
  exact h.multiply hx

end Billiards.Effective
end

section
noncomputable section

/-!
# A uniform Riemann sum bound, including negative arguments
-/

namespace Billiards.Effective
open Rounding
open scoped ContDiff

variable {f : ℝ → ℝ} {C : ℝ}

theorem one_interval (hf : ContDiff ℝ ∞ f) (hc : ∀ y, ‖deriv f y‖ ≤ C) (x d : ℝ) :
    ‖f x*d - (primitive f (x+d) - primitive f x)‖ ≤ C*‖d‖^2 := by
  have hd (y : ℝ) : HasDerivAt (fun t ↦ primitive f (x+t)) (f (x+y)) y := by
    have ha := (hasDerivAt_id' y).const_add x
    simpa only [Function.comp_def,mul_one] using ((primitive_deriv hf.continuous (x+y)).comp y ha)
  obtain ⟨u,hu,he⟩ := variation_origin hd d
  rw [add_zero] at he
  have hb : ‖u‖ ≤ ‖d‖ := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
    exact ⟨le_trans (le_min (by simp) (neg_abs_le d)) hu.1,
      le_trans hu.2 (max_le (abs_nonneg _) (le_abs_self d))⟩
  have hh := lip hf hc x (x+u)
  rw [add_sub_cancel_left,norm_sub_rev] at hh
  rw [he,← sub_mul,norm_mul,pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (hh.trans (mul_le_mul_of_nonneg_left hb ((norm_nonneg _).trans (hc 0)))) (norm_nonneg _)

def leftSum (f : ℝ → ℝ) (d : ℝ) (N : ℕ) := ∑ i ∈ Finset.range N, f (i*d) * d

theorem quadrature (hf : ContDiff ℝ ∞ f) (hc : ∀ y, ‖deriv f y‖ ≤ C) (d : ℝ) (N : ℕ) :
    ‖leftSum f d N - primitive f (N*d)‖ ≤ (N:ℝ) * (C*‖d‖^2) := by
  induction N with
  | zero => simp [leftSum]
  | succ N ih =>
    have h := one_interval hf hc (N*d) d
    have he : leftSum f d (N+1) - primitive f ((↑(N+1:ℕ):ℝ)*d) =
        (leftSum f d N - primitive f (N*d)) +
        (f (N*d)*d - (primitive f (N*d+d) - primitive f (N*d))) := by
      rw [leftSum,leftSum,Finset.sum_range_succ,Nat.cast_succ,add_mul,one_mul]
      ring
    rw [he,Nat.cast_succ,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add ih h)

def mesh (u : ℕ) (x : Number) (n : ℕ) := u + size x*2 + n

theorem quadrature_budget (x : Number) (u n : ℕ) :
    let m := mesh u x n
    (2:ℝ)^m * (2^u * ‖real x * step m‖^2) ≤ step n := by
  intro m
  rw [norm_mul,Real.norm_eq_abs (real x),Real.norm_eq_abs (step m),abs_of_pos (step_pos m),mul_pow]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (size_bound x) 2
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hh (sq_nonneg (step m))) (by positivity)) (by positivity)).trans_eq ?_
  calc
    _ = (2:ℝ)^(u+size x*2) * step m * (2^m*step m) := by
      rw [pow_add (2:ℝ) u,pow_mul (2:ℝ) (size x)]
      ring
    _ = step n := by
      have hs : (2:ℝ)^m * step m = 1 := mul_inv_cancel₀ (by positivity)
      rw [hs,mul_one]
      exact lipschitz_budget (u+size x*2) n

theorem binary_sum (hf : ContDiff ℝ ∞ f) {u : ℕ} (hc : ∀ y, ‖deriv f y‖ ≤ 2^u)
    (x : Number) (n : ℕ) :
    let m := mesh u x n
    ‖leftSum f (real x * step m) (2^m) - primitive f (real x)‖ ≤ step n := by
  intro m
  have h := quadrature hf hc (real x * step m) (2^m)
  rw [Nat.cast_pow,Nat.cast_ofNat,show (2:ℝ)^m * (real x * step m) = real x by
    rw [mul_left_comm,step,mul_inv_cancel₀ (by positivity),mul_one]] at h
  exact h.trans (quadrature_budget x u n)

end Billiards.Effective

/-!
## From dyadic sampling to effective primitives
-/

namespace Billiards.Effective
open Rounding
open scoped ContDiff

variable {f : ℝ → ℝ} {X : Type} [Primcodable X]

theorem Sampled.reindex (h : Sampled f) {d : X → Number} (hd : Computable d) :
    Names (fun x ↦ f (real (d x))) :=
  Names.reindex (f := fun y ↦ f (real y)) h hd

theorem leftSum_names (h : Sampled f) {d : X → Number} {m : X → ℕ}
    (hd : Computable d) (hm : Computable m) :
    Names (fun x ↦ leftSum f (real (d x)) (m x)) := by
  have hv : Computable (fun z : X × ℕ ↦ (z.2,(0:ℕ),(0:ℕ))) :=
    Computable.snd.pair ((Computable.const 0).pair (Computable.const 0))
  have hw : Names (fun z : X × ℕ ↦ f (z.2 * real (d z.1))) := by
    have he := h.reindex (mul_comp hv (hd.comp Computable.fst))
    have hl (n : ℕ) : real (n,0,0) = n := by simp [real]
    simpa only [real_mul,hl] using he
  exact (hw.multiply (Names.dyadic (hd.comp Computable.fst))).sum hm

theorem sample_primitive (hf : ContDiff ℝ ∞ f) (hs : Sampled f) {C : ℝ}
    (hc : ∀ x, ‖deriv f x‖ ≤ C) :
    Sampled (primitive f) := by
  obtain ⟨u,hu⟩ := pow_unbounded_of_one_lt C (show (1:ℝ) < 2 by norm_num)
  let m (z : Number × ℕ) := mesh u z.1 z.2
  have ha := Primrec.nat_add.to_comp
  have hm : Computable m :=
    ha.comp (ha.comp (Computable.const u) (Primrec.nat_mul.to_comp.comp
      (size_comp.comp Computable.fst) (Computable.const 2))) Computable.snd
  let d (z : Number × ℕ) := mul z.1 (1,0,m z)
  have hd : Computable d := mul_comp Computable.fst
    ((Computable.const 1).pair ((Computable.const 0).pair hm))
  have he (z : Number × ℕ) : real (d z) = real z.1 * step (m z) := by
    rw [show d z = mul z.1 (1,0,m z) from rfl,real_mul]
    simp [real,step]
  change Names (fun x ↦ primitive f (real x))
  refine (leftSum_names hs hd (Coding.Effective.twoPow hm)).diagonal ?_
  intro x n
  rw [he]
  exact binary_sum hf (fun y ↦ (hc y).trans hu.le) x n

end Billiards.Effective
end
end

section
/-!
# Effective smoothness of the fixed cutoff used in the optical corrections

This computes the normalization integral, the transition and the two
rescaled factors of the plateau. The program for derivatives is uniform
in the order. In particular it also works at the flat endpoints.
-/

namespace Billiards.Effective
open Rounding Optics.Gevrey

variable {X : Type} [Primcodable X] {g : ℝ → ℝ}

theorem SmoothName.apply {f : X → ℝ} (h : SmoothName g) (hf : Names f) :
    Names (fun x ↦ g (f x)) := by
  obtain ⟨μ,P,hm,hp,he⟩ := h
  obtain ⟨Q,hq,hd⟩ := hf
  have hs : Computable (fun z : X × ℕ ↦ μ (0,z.2)) :=
    hm.comp ((Computable.const 0).pair Computable.snd)
  have hv := hq.comp (Computable.fst.pair hs)
  refine ⟨fun z ↦ P (0,Q (z.1,μ (0,z.2)),z.2),
    hp.comp ((Computable.const 0).pair (hv.pair Computable.snd)),?_⟩
  intro x n
  simpa only [iteratedDeriv_zero] using he 0 n (f x) _ (hd x (μ (0,n)))

theorem integrate_all (h : AllOrders g) (hh : Sampled g) :
    Sampled (primitive g) := by
  obtain ⟨C,_,hc⟩ := h.order 2 (by norm_num)
  refine sample_primitive h.smooth hh (C := weight C 2 1) (fun x ↦ ?_)
  simpa only [iteratedDeriv_one] using hc 1 x

theorem transition_name : SmoothName transition := by
  have hu := integrate_all density_all density_sampled
  have h : Names (fun _ : Number ↦ mass) := by
    have hh := hu.reindex (show Computable (fun _ : Number ↦ ((1,0,0) : Number))
      from Computable.const _)
    simpa only [show real (1,0,0) = 1 by simp [real],mass] using hh
  have h₁ : Names (fun d : Number ↦ primitive density (real d)) := hu
  exact transition_all.effective ((h.inverse (fun _ ↦ mass_pos)).multiply h₁)

theorem cutoff_name : SmoothName cutoff := by
  have h₈ : Names (fun _ : Number ↦ (8:ℝ)) := by
    have h : Names (fun _ : Number ↦ real (8,0,0)) := Names.dyadic (Computable.const _)
    norm_num [real] at h
    exact h
  have h₃ : Names (fun _ : Number ↦ (3:ℝ)/2) := by
    have h : Names (fun _ : Number ↦ real (3,0,1)) := Names.dyadic (Computable.const _)
    convert h using 1
    funext _
    norm_num [real]
  have h₁₉ : Names (fun _ : Number ↦ (19:ℝ)/2) := by
    have h : Names (fun _ : Number ↦ real (19,0,1)) := Names.dyadic (Computable.const _)
    convert h using 1
    funext _
    norm_num [real]
  have hd : Names real := Names.dyadic Computable.id
  have hl := transition_name.apply ((h₈.multiply hd).add h₃)
  have hr := transition_name.apply ((h₈.neg.multiply hd).add h₁₉)
  exact cutoff_all.effective (hl.multiply hr)

end Billiards.Effective
end

section
noncomputable section

/-!
# Extending a grid sampler to real arguments

The derivative of the extended wall need not be globally bounded. A
coarse approximation of the input suffices to control its local size.
-/

namespace Billiards.Effective
open Rounding
open scoped ContDiff

variable {X : Type} [Primcodable X] {f : X → ℝ} {g : ℝ → ℝ}

theorem Names.natural (k : ℕ) : Names (fun _ : X ↦ (k:ℝ)) := by
  have h : Names (fun _ : X ↦ real (k,0,0)) := Names.dyadic (Computable.const _)
  simpa [real] using h

theorem local_error (hg : ContDiff ℝ ∞ g) (hd : ∀ t, |deriv g t| ≤ 1+|t|)
    {x y : ℝ} {a : ℕ} (hx : ‖x‖ ≤ 2^a) (hy : ‖y-x‖ ≤ 1) :
    ‖g y - g x‖ ≤ 2^(a+2)*‖y-x‖ := by
  have he (t : ℝ) : HasDerivAt (fun z ↦ g (x+z)) (deriv g (x+t)) t := by
    simpa only [Function.comp_def,mul_one] using
      ((hg.differentiable (by simp) (x+t)).hasDerivAt.comp t
        ((hasDerivAt_id' t).const_add x))
  obtain ⟨u,hu,hh⟩ := variation_origin he (y-x)
  rw [show x + (y-x) = y by ring,add_zero] at hh
  rw [hh,norm_mul,Real.norm_eq_abs (deriv g _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.norm_eq_abs] at hx hy
  rw [pow_add]
  have ha : (1:ℝ) ≤ 2^a := one_le_pow₀ (by norm_num)
  linarith [hd (x+u),abs_add_le x u,abs_between hu]

theorem Sampled.at_names (h : Sampled g) (hg : ContDiff ℝ ∞ g)
    (hd : ∀ t, |deriv g t| ≤ 1+|t|) (hf : Names f) :
    Names (fun x ↦ g (f x)) := by
  obtain ⟨a,ha,hb⟩ := hf.bounded
  obtain ⟨P,hp,he⟩ := hf
  let m (z : X × ℕ) := a z.1 + 2 + z.2
  have hm : Computable m := Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (ha.comp Computable.fst) (Computable.const 2)) Computable.snd
  refine (h.reindex (hp.comp (Computable.fst.pair hm))).diagonal ?_
  intro x n
  have hl : step (a x + 2 + n) ≤ 1 :=
    (inv_le_one₀ (by positivity : (0:ℝ) < 2^(a x + 2 + n))).mpr (one_le_pow₀ (by norm_num))
  have hh := he x (a x + 2 + n)
  exact (local_error hg hd (hb x) (hh.trans hl)).trans
    ((mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2^(a x + 2))).trans_eq
      (lipschitz_budget (a x + 2) n))

end Billiards.Effective

/-! # A certified evaluator for the smooth maximum of the four walls -/

namespace Billiards.Optics.Gevrey.Seal
open Effective
open Rounding (gap gap_pos)
variable {I : Type} [Primcodable I] {a b : I → ℝ}

theorem ramp_names (h : Names a) : Names (fun i ↦ ramp (a i)) := by
  have hs : Sampled ramp := integrate_all transition_all
    (transition_name.apply (show Names real from Names.dyadic Computable.id))
  refine hs.at_names ramp_smooth (fun t ↦ ?_) h
  rw [(ramp_deriv t).deriv,abs_of_nonneg (transition_range t).1]
  exact (transition_range t).2.trans (le_add_of_nonneg_right (abs_nonneg _))

theorem gap_names : Names (fun _ : I ↦ gap) := by
  have hh : Names (fun _ : I ↦ (20:ℝ)) := by
    simpa using (Names.natural (X := I) 20)
  have ht : Names (fun _ : I ↦ (4:ℝ)) := by
    simpa using (Names.natural (X := I) 4)
  have h := (Names.one.neg.quotient hh (fun _ ↦ by norm_num)).exponential
  exact (Names.one.sub h).quotient ht (fun _ ↦ by norm_num)

theorem max_names (ha : Names a) (hb : Names b) :
    Names (fun i ↦ smoothMax gap (a i) (b i)) := by
  have h : Names (fun _ : I ↦ offset) := Names.one.sub (ramp_names Names.one)
  have hu := ((ha.sub hb).quotient gap_names (fun _ ↦ gap_pos)).add h
  exact hb.add (gap_names.multiply (ramp_names hu))

theorem merge_names {c d : I → ℝ} (ha : Names a) (hb : Names b) (hc : Names c) (hd : Names d) :
    Names (fun i ↦ merge (a i) (b i) (c i) (d i)) :=
  max_names (max_names ha hb) (max_names hc hd)

end Billiards.Optics.Gevrey.Seal

/-!
## Computing the extension of an optical arc

Only the initial height and the slope on the short arc are needed. The
slope is sampled after clipping the argument into the given interval.
The hypothesis is local even when the extended graph is sampled on all
of the real line.
-/

namespace Billiards.Optics.Gevrey.Seal
open Effective Rounding
open scoped ContDiff

variable {J : Collar} {g : ℝ → ℝ}

structure CollarNames (J : Collar) : Prop where
  left : Names (fun _ : Number ↦ J.a)
  right : Names (fun _ : Number ↦ J.b)

theorem sample_clamp (h : CollarNames J) : Sampled (clamp J) := by
  have hd : Names real := Names.dyadic Computable.id
  have hw := h.right.sub h.left
  have ha := transition_name.apply ((hd.add h.right).quotient hw (fun _ ↦ sub_pos.mpr J.gap))
  have hb := transition_name.apply ((h.right.sub hd).quotient hw (fun _ ↦ sub_pos.mpr J.gap))
  exact integrate_all (gate_all J) (ha.multiply hb)

structure ArcNames (J : Collar) (g : ℝ → ℝ) : Prop where
  center : Names (fun _ : Number ↦ g 0)
  slope : ∀ t : Number → ℝ, Names t → (∀ d, |t d| ≤ J.b) → Names (fun d ↦ deriv g (t d))

theorem sample_velocity (hj : CollarNames J) (h : ArcNames J g) : Sampled (velocity J g) := by
  have hc : Names (fun d : Number ↦ clamp J (real d)) := sample_clamp hj
  have hd : Names real := Names.dyadic Computable.id
  have ht : Names (fun _ : Number ↦ (32:ℝ)) := by simpa using (Names.natural (X := Number) 32)
  exact (h.slope _ hc (fun _ ↦ clamp_range _ _)).add
    ((hd.sub hc).quotient ht (fun _ ↦ by norm_num))

theorem bounded_acceleration (h : Arc J g) (hg : Jets {x | |x| ≤ J.b} g) :
    ∃ C : ℝ, ∀ x, ‖deriv (velocity J g) x‖ ≤ C := by
  obtain ⟨D,_,hD⟩ := hg.order 2 (by norm_num)
  refine ⟨weight D 2 2 + 1,fun x ↦ ?_⟩
  have hd := ((show ContDiffAt ℝ ∞ (deriv g) (clamp J x) from
    (h.smooth _ (clamp_range J x)).derivWithin le_rfl).differentiableAt (by simp)).hasDerivAt
  have hs := clamp_deriv J x
  have hv : HasDerivAt (velocity J g)
      (deriv (deriv g) (clamp J x) * gate J x + (1-gate J x)/32) x :=
    (hd.comp x hs).add (((hasDerivAt_id' x).sub hs).div_const _)
  have ha := hD 2 (clamp J x) (clamp_range J x)
  rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one] at ha
  rw [hv.deriv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Real.norm_eq_abs (gate J x),abs_of_nonneg (gate_range J x).1]
    exact (mul_le_of_le_one_right (norm_nonneg _) (gate_range J x).2).trans ha
  · rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(gate_range J x).1,(gate_range J x).2]

theorem sample_wall (h : Arc J g) (hg : Jets {x | |x| ≤ J.b} g)
    (hj : CollarNames J) (ha : ArcNames J g) : Sampled (wall h).g := by
  obtain ⟨C,hC⟩ := bounded_acceleration h hg
  have hs : Names (fun d : Number ↦ primitive (velocity J g) (real d)) :=
    sample_primitive (velocity_smooth h) (sample_velocity hj ha) hC
  exact ha.center.add hs

theorem wall_growth (h : Arc J g) (x : ℝ) : |deriv (wall h).g x| ≤ 1+|x| := by
  change |deriv (extendGraph J g) x| ≤ _
  rw [(extended_deriv h x).deriv,velocity]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 32)]
  linarith [h.slope _ (clamp_range J x),(abs_clamp J x).2,abs_nonneg x]

end Billiards.Optics.Gevrey.Seal

/-!
## Recovering optical slopes on the closed strip

At the endpoints of the interval the standard symmetric difference would
query the unknown extension. First shrink the interval by a factor 1-h,
then take a symmetric difference of width 2bh. Both queries remain in
the original interval even when the input is an endpoint.
-/

namespace Billiards.Optics.Gevrey.Seal
open Effective Rounding Set
open scoped ContDiff
variable {J : Collar} {g : ℝ → ℝ}

def lo (b x h : ℝ) := (1-h)*x-h*b
def hi (b x h : ℝ) := (1-h)*x+h*b

theorem inner_pair {x b h : ℝ} (hb : 0 < b) (hx : |x| ≤ b) (hp : 0 < h) (hs : h ≤ 1) :
    lo b x h < hi b x h ∧
    ∀ t ∈ Icc (lo b x h) (hi b x h), |t| ≤ b ∧ ‖t-x‖ ≤ h*(2*b) := by
  unfold lo hi
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  refine ⟨by linarith [mul_pos hp hb],fun t ht ↦ ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hs)
  have h₂ := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hs)
  have h₃ := mul_le_mul_of_nonneg_left hl hp.le
  have h₄ := mul_le_mul_of_nonneg_left hu hp.le
  rw [Real.norm_eq_abs,abs_le,abs_le]
  constructor <;> constructor <;> linarith [ht.1,ht.2]

theorem secant_error {x h C : ℝ} (hg : Jets {t | |t| ≤ J.b} g)
    (hc : ∀ t, |t| ≤ J.b → ‖deriv (deriv g) t‖ ≤ C) (hx : |x| ≤ J.b)
    (hp : 0 < h) (hs : h ≤ 1) :
    ‖(g (hi J.b x h) - g (lo J.b x h)) / (hi J.b x h - lo J.b x h) - deriv g x‖ ≤
      C*(2*J.b)*h := by
  obtain ⟨hlt,hin⟩ := inner_pair (J.positive.trans J.gap) hx hp hs
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
    (fun t ht ↦ (hg.smooth _ (hin t ht).1).continuousAt.continuousWithinAt)
    (fun t ht ↦ ((hg.smooth _ (hin t (Ioo_subset_Icc_self ht)).1).differentiableAt
      (by simp)).hasDerivAt)
  have hd (t : ℝ) (ht : t ∈ Icc (-J.b) J.b) : HasDerivAt (deriv g) (deriv (deriv g) t) t :=
    ((hg.diff.smooth t (abs_le.mpr ht)).differentiableAt (by simp)).hasDerivAt
  obtain ⟨hum,hux⟩ := hin u (Ioo_subset_Icc_self hu)
  rw [← he]
  have hl := (convex_Icc (-J.b) J.b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hd t ht).hasDerivWithinAt) (fun t ht ↦ hc t (abs_le.mpr ht))
    (abs_le.mp hx) (abs_le.mp hum)
  exact hl.trans ((mul_le_mul_of_nonneg_left hux ((norm_nonneg _).trans (hc x hx))).trans_eq
    (by ring))

/-- This is a pointwise evaluation hypothesis solely for the given short
arc. All requested arguments must lie in the closed strip. -/
def LocalValues (J : Collar) (g : ℝ → ℝ) : Prop :=
  ∀ t : Number × ℕ → ℝ, Names t → (∀ d, |t d| ≤ J.b) → Names (fun d ↦ g (t d))

theorem LocalValues.arc_names (h : LocalValues J g) (hj : CollarNames J)
    (hg : Jets {t | |t| ≤ J.b} g) : ArcNames J g := by
  have hb := J.positive.trans J.gap
  have h₀ : Names (fun _ : Number × ℕ ↦ (0:ℝ)) := by
    simpa using (Names.natural (X := Number × ℕ) 0)
  refine ⟨(h _ h₀ (fun _ ↦ by simpa using hb.le)).reindex
    (Computable.id.pair (Computable.const 0)),?_⟩
  intro t ht hx
  obtain ⟨D,_,hD⟩ := hg.order 2 (by norm_num)
  let C := weight D 2 2
  have hc (x : ℝ) (hu : |x| ≤ J.b) : ‖deriv (deriv g) x‖ ≤ C := by
    simpa only [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one] using hD 2 x hu
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (C*(2*J.b)) (show (1:ℝ) < 2 by norm_num)
  let r (z : Number × ℕ) := step (k+z.2)
  have hr : Names r := by
    have hm : Computable (fun z : Number × ℕ ↦ k+z.2) :=
      Primrec.nat_add.to_comp.comp (Computable.const k) Computable.snd
    have ha : Names (fun z : Number × ℕ ↦ real (1,0,k+z.2)) :=
      Names.dyadic ((Computable.const 1).pair ((Computable.const 0).pair hm))
    simpa [r,step,real] using ha
  have hp (z : Number × ℕ) : 0 < r z := step_pos _
  have hs (z : Number × ℕ) : r z ≤ 1 :=
    (inv_le_one₀ (by positivity : (0:ℝ) < 2^(k+z.2))).mpr (one_le_pow₀ (by norm_num))
  have ha := (Names.one.sub hr).multiply (ht.reindex Computable.fst)
  have hw := hr.multiply (hj.right.reindex Computable.fst)
  have hh (z : Number × ℕ) := inner_pair hb (hx z.1) (hp z) (hs z)
  have hL := h _ (ha.sub hw) (fun z ↦ ((hh z).2 _ ⟨le_rfl,(hh z).1.le⟩).1)
  have hR := h _ (ha.add hw) (fun z ↦ ((hh z).2 _ ⟨(hh z).1.le,le_rfl⟩).1)
  have hm := (hR.sub hL).quotient ((ha.add hw).sub (ha.sub hw))
    (fun z ↦ sub_pos.mpr (hh z).1)
  refine hm.diagonal (fun x n ↦ ?_)
  exact (secant_error hg hc (hx x) (hp (x,n)) (hs (x,n))).trans
    ((mul_le_mul_of_nonneg_right hk.le (hp (x,n)).le).trans_eq (lipschitz_budget k n))

end Billiards.Optics.Gevrey.Seal
end
end

section
noncomputable section

/-! # Computing every derivative of the closed curve from three local arcs -/

namespace Billiards.Optics.Gevrey.Seal
open Effective Entropy Rounding Polar Set

structure WallData (W : Wall) : Prop where
  jets : Global W.g
  values : Sampled W.g
  growth : ∀ x, |deriv W.g x| ≤ 1+|x|

theorem wall_data {J : Collar} {g : ℝ → ℝ} (h : Arc J g) (hg : Jets {x | |x| ≤ J.b} g)
    (hj : CollarNames J) (ha : ArcNames J g) : WallData (wall h) :=
  ⟨wall_global h hg,sample_wall h hg hj ha,wall_growth h⟩

theorem WallData.evaluate {W : Wall} (h : WallData W) {I : Type} [Primcodable I]
    {a : I → ℝ} (ha : Names a) : Names (fun i ↦ W.g (a i)) :=
  h.values.at_names W.smooth h.growth ha

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Frame E} {L R C : Wall}

theorem sample_field (f : Frame E) (hl : WallData L) (hr : WallData R) (hc : WallData C) :
    PolarSamples f (field f L R C) := by
  have hb : Names (fun z : Number × Number ↦ real z.2) := Names.dyadic Computable.snd
  have hx := hb.multiply (samples_cos.reindex Computable.fst)
  have hy := hb.multiply (samples_sin.reindex Computable.fst)
  unfold PolarSamples field
  simp_rw [x_eq,y_eq]
  exact merge_names ((hl.evaluate hy).sub hx).exponential ((hr.evaluate hy).add hx).exponential
    ((hc.evaluate hx).sub hy).exponential ((hc.evaluate hx).add hy).exponential

set_option maxHeartbeats 700000 in
theorem effective_closure [ProperSpace E] (full : Full f)
    (hl : WallData L) (hr : WallData R) (hc : WallData C) :
    let F := field f L R C
    let hf : Positive F := field_positive full L R C
    let O := hf.oval (hf.compact (bounded full L R C)) (origin L R C f)
    ∃ γ : ℝ → E, Parametrizes O γ ∧ NamedCurve f γ ∧
      Global (X f ∘ γ) ∧ Global (Y f ∘ γ) := by
  intro F hf O
  have h₀ : F 0 < 1 := origin L R C f
  have hk : IsCompact (domain F) := hf.compact (bounded full L R C)
  obtain ⟨r,hp,hd,hper,he⟩ := radius f hf h₀ hk
  have hg := radius_global hf h₀ hl.jets hr.jets hc.jets hp hd he
  have hx : Global (X f ∘ curve f r) := by
    rw [show X f ∘ curve f r = fun t ↦ r t * Real.cos t from funext fun _ ↦ x_eq f _ _]
    exact fun S hs ↦ (hg S hs).mul (cos_global S hs)
  have hy : Global (Y f ∘ curve f r) := by
    rw [show Y f ∘ curve f r = fun t ↦ r t * Real.sin t from funext fun _ ↦ y_eq f _ _]
    exact fun S hs ↦ (hg S hs).mul (sin_global S hs)
  have ht : Function.Periodic (curve f r) (2*Real.pi) := by
    intro t
    rw [curve,curve,hper t,periodic_direction f t]
  have hn := named_curve hf h₀ hk (sample_field f hl hr hc) hp he ht hx hy
  refine ⟨curve f r,⟨hd.smul (smooth_direction f),ht,regular f r hp hd,
    fun _ _ ↦ simple f r hp,?_⟩,hn,hx,hy⟩
  ext p
  change p ∈ range (curve f r) ↔ p ∈ frontier (domain F)
  constructor
  · rintro ⟨t,rfl⟩
    exact hf.frontier_mem h₀ (he t)
  intro hx'
  have h₁ := hf.boundary hx'
  have hne : p ≠ 0 := fun e ↦ h₀.ne (e ▸ h₁)
  have hu := norm_pos_iff.mpr hne
  obtain ⟨t,ht'⟩ := onto full (norm_dir hu)
  have hh : ‖p‖ • direction f t = p := by rw [ht',rescale_dir]
  have hq := radial_unique hf h₀ (hp t)
    (show F (r t • direction f t) = 1 from he t) hu (by rw [hh,h₁])
  exact ⟨t,by rw [curve,← hq,hh]⟩

end Billiards.Optics.Gevrey.Seal

/-! # Effective closure requires optical data only at the two side arcs -/

namespace Billiards.Effective

variable {I : Type} [Primcodable I] {u : I → ℝ}

theorem Names.positive_root (h : Names u) (hp : ∀ i, 0 < u i) :
    Names (fun i ↦ Real.sqrt (u i)) := by
  have ht : Names (fun z : I × Number ↦ real z.2) := Names.dyadic Computable.snd
  have hu := (ht.multiply ht).quotient (h.reindex Computable.fst) (fun z ↦ hp z.1)
  refine crossing (fun i ↦ Real.sqrt_pos.mpr (hp i)) (fun i t ↦ t*t/u i) ?_ ?_ hu
  · intro i t ht₀
    rw [div_lt_iff₀ (hp i),one_mul,← sq]
    constructor <;> intro hh <;> nlinarith [Real.sq_sqrt (hp i).le,Real.sqrt_pos.mpr (hp i)]
  · intro i t ht₀
    rw [lt_div_iff₀ (hp i),one_mul,← sq]
    constructor <;> intro hh <;> nlinarith [Real.sq_sqrt (hp i).le,Real.sqrt_pos.mpr (hp i)]

end Billiards.Effective

namespace Billiards.Optics.Gevrey.Seal
open Effective Rounding

variable {ρ δ : ℝ}

theorem collar_names (hδ : 0 < δ) (hd : Names (fun _ : Number ↦ δ)) :
    CollarNames (collar hδ) := by
  have h₂ : Names (fun _ : Number ↦ (2:ℝ)) := by simpa using (Names.natural (X := Number) 2)
  exact ⟨hd,h₂.multiply hd⟩

theorem cap_wall_data (hr : 0 < ρ) (hs : ρ ≤ 1/1024) (hn : Names (fun _ : Number ↦ ρ)) :
    WallData (wall (cap_arc hr hs)) := by
  have h₂ : Names (fun _ : Number ↦ (2:ℝ)) := by simpa using (Names.natural (X := Number) 2)
  have h₈ : Names (fun _ : Number ↦ (8:ℝ)) := by simpa using (Names.natural (X := Number) 8)
  have h₁₅ : Names (fun _ : Number ↦ (15:ℝ)) := by simpa using (Names.natural (X := Number) 15)
  have hj : CollarNames (capCollar hr) := ⟨hn.quotient h₂ (fun _ ↦ by norm_num),
    (h₈.multiply hn).quotient h₁₅ (fun _ ↦ by norm_num)⟩
  refine wall_data _ (cap_jets hr) hj ⟨?_,?_⟩
  · rw [show cap ρ 0 = -1-ρ by simp [cap,Real.sqrt_sq hr.le]]
    exact Names.one.neg.sub hn
  intro t ht hb
  have hp (i : Number) : 0 < ρ^2-(t i)^2 := by
    have hl : |t i| ≤ 8*ρ/15 := hb i
    have hl' := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs] at hl'
    nlinarith [sq_pos_of_pos hr]
  have hu : Names (fun i ↦ ρ^2-(t i)^2) := by
    simpa only [sq] using (hn.multiply hn).sub (ht.multiply ht)
  have he : (fun i ↦ deriv (cap ρ) (t i)) =
      fun i ↦ t i / Real.sqrt (ρ^2-(t i)^2) := funext fun i ↦ (cap_deriv (hp i)).deriv
  rw [he]
  exact ht.quotient (hu.positive_root hp) (fun i ↦ Real.sqrt_pos.mpr (hp i))

end Billiards.Optics.Gevrey.Seal
end
end
