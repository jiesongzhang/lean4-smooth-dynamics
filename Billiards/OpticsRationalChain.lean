module

public import Billiards.OpticsRational
public import Billiards.OpticsChain

@[expose] public section

/-!
# Finite arithmetic sweeps on a possibly infinite chain

An evaluation asks only for finitely many rows. The sum of all local
rounding errors is bounded independently of the number of mirrors and
the number of iterations already performed.
-/

namespace Billiards.Optics.Rational

structure Data where
  a : Vec
  b : Vec
  prev : Bool
  next : Bool

def leg (n : ℕ) (r : ℚ) (a x y : Vec) :=
  unit n (a + r • (x-y))

def Data.step (D : Data) (n : ℕ) (r : ℚ) (x y z : Vec) :=
  unit n (leg n r D.a x (if D.prev then y else 0) +
    leg n r D.b x (if D.next then z else 0))

/-- This recursion is executable on a computable row function. -/
def iterate (S : ℤ → Data) (n : ℕ) (r : ℚ) : ℕ → ℤ → Vec
  | 0 => fun _ => 0
  | k+1 => fun i => (S i).step n r (iterate S n r k i)
      (iterate S n r k (i-1)) (iterate S n r k (i+1))

theorem local_rows {S T : ℤ → Data} (n : ℕ) (r : ℚ) (k : ℕ) (i : ℤ)
    (h : ∀ j : ℤ, i-k < j → j < i+k → S j = T j) :
    iterate S n r k i = iterate T n r k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [iterate]
    rw [h i (by omega) (by omega),
      ih i (fun j _ _ => h j (by omega) (by omega)),
      ih (i-1) (fun j _ _ => h j (by omega) (by omega)),
      ih (i+1) (fun j _ _ => h j (by omega) (by omega))]

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Represents (f : Frame E) (D : Data) (M : Site E) : Prop where
  left : value f D.a = M.row.a
  right : value f D.b = M.row.b
  prev : D.prev = M.usePrev
  next : D.next = M.useNext

variable {f : Frame E} {r : ℚ} {η : ℝ}

theorem leg_error (hr : |(r:ℝ)| ≤ (1:ℝ)/1024) {a u v : Vec} {b x y : E}
    (ha : value f a = b) (hb : 1 ≤ ‖b‖) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hu : ‖x-value f u‖ ≤ η) (hv : ‖y-value f v‖ ≤ η) (n : ℕ) :
    ‖dir (chord (r:ℝ) b x y) - value f (leg n r a u v)‖ ≤ η/128 + 2*precision n := by
  have hd : ‖(x-y) - (value f u-value f v)‖ ≤ 2*η := by
    rw [show (x-y) - (value f u-value f v) = (x-value f u) - (y-value f v) by abel]
    linarith [norm_sub_le (x-value f u) (y-value f v)]
  have h := unit_error f n (a + r • (u-v)) (chord_length hr hb hx hy)
  refine h.trans ?_
  rw [value_add,ha,value_mul,value_sub,chord,add_sub_add_left_eq_sub,← smul_sub,norm_smul,
    Real.norm_eq_abs]
  linarith [mul_le_mul hr hd (norm_nonneg _) (by norm_num)]

theorem pick_value (f : Frame E) (b : Bool) (v : Vec) :
    value f (if b then v else 0) = pick b (value f v) := by
  cases b <;> simp [pick]

theorem Represents.step_error {D : Data} {M : Site E} (h : Represents f D M)
    (hr : |(r:ℝ)| ≤ (1:ℝ)/1024) {x y z : E} {u v w : Vec}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hu : ‖x-value f u‖ ≤ η) (hv : ‖y-value f v‖ ≤ η)
    (hw : ‖z-value f w‖ ≤ η) (n : ℕ) :
    ‖M.row.update (r:ℝ) x (pick M.usePrev y) (pick M.useNext z) -
      value f (D.step n r u v w)‖ ≤ η/2 + 18*precision n := by
  have hv' : ‖pick M.usePrev y - value f (if D.prev then v else 0)‖ ≤ η := by
    rw [pick_value,h.prev]
    exact pick_diff _ hv
  have hw' : ‖pick M.useNext z - value f (if D.next then w else 0)‖ ≤ η := by
    rw [pick_value,h.next]
    exact pick_diff _ hw
  have ha := leg_error hr h.left M.row.leftLength hx (pick_bound _ hy) hu hv' n
  have hb := leg_error hr h.right M.row.rightLength hx (pick_bound _ hz) hu hw' n
  have hc := M.row.no_cancellation hr hx (pick_bound M.usePrev hy) (pick_bound M.useNext hz)
  have hs : (1:ℝ)/2 ≤ ‖dir (chord (r:ℝ) M.row.a x (pick M.usePrev y)) +
      dir (chord (r:ℝ) M.row.b x (pick M.useNext z))‖ := by linarith
  unfold Row.update Data.step
  apply (unit_error f n _ hs).trans
  rw [value_add]
  have he := add_dist_le (dir (chord (r:ℝ) M.row.a x (pick M.usePrev y)))
    (dir (chord (r:ℝ) M.row.b x (pick M.useNext z)))
    (value f (leg n r D.a u (if D.prev then v else 0)))
    (value f (leg n r D.b u (if D.next then w else 0)))
  linarith [(norm_nonneg _).trans hu]

theorem iterate_error {S : ℤ → Data} {T : ℤ → Site E} {X : ℤ → E}
    (h : ∀ i, Represents f (S i) (T i))
    (hr : |(r:ℝ)| ≤ (1:ℝ)/1024) (hx : Solves T (r:ℝ) X) (n k : ℕ) (i : ℤ) :
    ‖X i - value f (iterate S n r k i)‖ ≤ precision k + 36*precision n := by
  induction k generalizing i with
  | zero =>
    rw [iterate, value_zero, sub_zero, show precision 0 = 1 by norm_num [precision]]
    linarith [hx.bound i,precision_pos n]
  | succ k ih =>
    have he := (h i).step_error hr (hx.bound i) (hx.bound (i-1)) (hx.bound (i+1))
      (ih i) (ih (i-1)) (ih (i+1)) n
    rw [hx i, sweep, iterate, show precision (k+1) = precision k / 2 by
      rw [precision,precision,pow_succ]
      ring]
    linarith

end

/-- To request n bits use n+6 sweeps at n+6 places of binary length precision. -/
def approximate (S : ℤ → Data) (r : ℚ) (n : ℕ) (i : ℤ) :=
  iterate S (n+6) r (n+6) i

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Frame E} {r : ℚ}

/-- Verified binary precision at any index of the true fixed point. -/
theorem approximate_error {S : ℤ → Data} {T : ℤ → Site E}
    (h : ∀ i, Represents f (S i) (T i))
    (hr : |(r:ℝ)| ≤ (1:ℝ)/1024) (n : ℕ) (i : ℤ) :
    ‖normals T hr i - value f (approximate S r n i)‖ ≤ 1/2^n := by
  have he := iterate_error h hr (normals_solve T hr) (n+6) (n+6) i
  apply he.trans
  have hp : precision (n+6) = precision n / 64 := by
    rw [precision,precision,pow_add]
    ring
  rw [hp]
  change precision n / 64 + 36 * (precision n / 64) ≤ precision n
  linarith [precision_pos n]

end Billiards.Optics.Rational
