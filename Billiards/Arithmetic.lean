module

public import Billiards.Products
public import Billiards.Roots
public import Billiards.SquareBudget

@[expose] public section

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
