module

public import Billiards.Arithmetic
public import Billiards.Differences
public import Billiards.ExtendWall
public import Billiards.FiniteSum
public import Billiards.Oracle
public import Billiards.SquareBudget

@[expose] public section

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
