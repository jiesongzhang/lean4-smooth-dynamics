module

public import Billiards.Signed
public import Billiards.Differences

/-!
# Forward differences computed by a finite table

Row k contains the kth forward quotients. Only the first n-k entries
are used, so the boundary convention for the last k entries is immaterial.
-/

@[expose] public section
namespace Billiards.Effective

def nextRow (m n : ℕ) (l : List Number) :=
  tabulate (fun i ↦ quotient m (l.getI i) (l.getI (i+1))) n

def row (m n k : ℕ) (g : ℕ → Number) := (nextRow m n)^[k] (tabulate g n)

theorem row_zero {n i : ℕ} (m : ℕ) (g : ℕ → Number) (h : i < n) :
    (row m n 0 g).getI i = g i := entry g h

theorem row_succ {n i : ℕ} (m k : ℕ) (g : ℕ → Number) (h : i < n) :
    (row m n (k+1) g).getI i = quotient m
      ((row m n k g).getI i) ((row m n k g).getI (i+1)) := by
  unfold row
  rw [Function.iterate_succ_apply']
  exact entry _ h

variable {X : Type} [Primcodable X]

theorem get_comp {l : X → List Number} {i : X → ℕ} (hl : Computable l) (hi : Computable i) :
    Computable (fun x ↦ (l x).getI (i x)) := Primrec.list_getI.to_comp.comp hl hi

theorem next_comp {l : X → List Number} {m n : X → ℕ} (hm : Computable m) (hn : Computable n)
    (hl : Computable l) : Computable (fun x ↦ nextRow (m x) (n x) (l x)) := by
  unfold nextRow
  apply tabulate_comp _ hn
  change Computable (fun z : X × ℕ ↦ quotient (m z.1) ((l z.1).getI z.2) ((l z.1).getI (z.2+1)))
  exact quotient_comp (hm.comp Computable.fst)
    (get_comp (hl.comp Computable.fst) Computable.snd)
    (get_comp (hl.comp Computable.fst) (Computable.succ.comp Computable.snd))

theorem row_comp {g : X → ℕ → Number} {m n k : X → ℕ}
    (hm : Computable m) (hn : Computable n) (hk : Computable k) (hg : Computable₂ g) :
    Computable (fun x ↦ row (m x) (n x) (k x) (g x)) := by
  have hs : Computable₂ (fun x : X ↦ fun s : ℕ × List Number ↦ nextRow (m x) (n x) s.2) :=
    (next_comp (hm.comp Computable.fst) (hn.comp Computable.fst)
      (Computable.snd.comp Computable.snd)).to₂
  apply (Computable.nat_rec hk (tabulate_comp hg hn) hs).of_eq
  intro x
  induction k x with
  | zero => rfl
  | succ j ih =>
    simp only [ih,row,Function.iterate_succ_apply']

theorem row_error {n : ℕ} (m : ℕ) (g : ℕ → Number) (f : ℝ → ℝ) (x ε : ℝ)
    (h : ∀ i < n, ‖real (g i) - f (x + i * step m)‖ ≤ ε)
    (k i : ℕ) (hi : i+k < n) :
    ‖real ((row m n k g).getI i) - forward (step m) f k (x + i * step m)‖ ≤
      (2 / step m)^k * ε := by
  induction k generalizing i with
  | zero =>
    rw [row_zero (i := i) m g hi,pow_zero,one_mul]
    exact h i hi
  | succ k ih =>
    have h₀ := ih i (by omega)
    have h₁ := ih (i+1) (by omega)
    rw [row_succ m k g (by omega),real_quotient]
    rw [show forward (step m) f (k+1) = diff (step m) (forward (step m) f k) from
      Function.iterate_succ_apply' _ _ _,diff]
    have he : x + (↑(i+1:ℕ) : ℝ)*step m = x + i*step m + step m := by push_cast; ring
    rw [he] at h₁
    rw [← sub_div,sub_sub_sub_comm,norm_div,Real.norm_eq_abs (step m),abs_of_pos (step_pos m)]
    refine (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add h₁ h₀))
      (step_pos _).le).trans_eq ?_
    rw [pow_succ]
    ring

end Billiards.Effective
