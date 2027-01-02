module

public import Billiards.OpticsRationalChain
public import Billiards.OpticsReference

@[expose] public section

/-!
# Evaluating the optical slope from rational endpoint coordinates

We clip the horizontal component of the approximate forward direction
at zero. This prevents a small denominator and has no effect on the
true optical formula. Two rational solves suffice also for the pair
of semi-infinite limiting fields.
-/

open scoped InnerProductSpace

namespace Billiards.Optics.Rational

def slope (x : Vec) : ℚ := -x.2 / (1 + max x.1 0)

def velocity (S : ℤ → Data) (r : ℚ) (n : ℕ) (a : Vec) (i : ℤ) :=
  leg (n+3) r a (approximate S r (n+3) i) 0

def startChord (x y : Vec) : Vec := (-x.1,1-y.1)
def endChord (x y : Vec) : Vec := (-x.2,-1-y.2)
def diameter : Vec := (0,2)
def up : Data := ⟨diameter,diameter,true,true⟩
def down : Data := ⟨-diameter,-diameter,true,true⟩
def start (a : Vec) : Data := ⟨a,diameter,false,true⟩
def finish (b : Vec) : Data := ⟨-diameter,b,true,false⟩
def core (i : ℤ) := if i%2 = 0 then up else down

def leftPlan (a : Vec) (i : ℤ) : Data := if i = 0 then start a else core i
def rightPlan (b : Vec) (i : ℤ) : Data :=
  if i = 0 then finish b else if i%2 = 0 then down else up
def finitePlan (a b : Vec) (d : ℕ) (i : ℤ) : Data :=
  if i = 0 then start a else if i = (d:ℤ) then finish b else core i

def finite (d : ℕ) (r : ℚ) (n : ℕ) (x y : Vec) : Vec :=
  let a := startChord x y
  let b := endChord x y
  let S := finitePlan a b d
  (slope (velocity S r n a 0),slope (-velocity S r n b d))

def limit (r : ℚ) (n : ℕ) (x y : Vec) : Vec :=
  let a := startChord x y
  let b := endChord x y
  (slope (velocity (leftPlan a) r n a 0),slope (-velocity (rightPlan b) r n b 0))

noncomputable section

def pair (x : Vec) : Pair := ((x.1:ℝ),(x.2:ℝ))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Frame E} {r : ℚ}

theorem value_neg (f : Frame E) (a : Vec) : value f (-a) = -value f a := by
  simpa using value_sub f 0 a

theorem slope_error {u : E} (hu : 0 ≤ ⟪u,f.H⟫_ℝ) (hn : ‖u‖ ≤ 1) (x : Vec) :
    |f.slope u - (slope x : ℝ)| ≤ 2 * ‖u-value f x‖ := by
  have hm : ((max x.1 0:ℚ):ℝ) = max (x.1:ℝ) 0 := by
    rcases le_total 0 x.1 with h|h
    · rw [max_eq_left h,max_eq_left (by exact_mod_cast h : 0 ≤ (x.1:ℝ))]
    · rw [max_eq_right h,max_eq_right (by exact_mod_cast h : (x.1:ℝ) ≤ 0)]
      simp
  have hs : (slope x:ℝ) = -(x.2:ℝ) / (1 + max (x.1:ℝ) 0) := by
    rw [slope,Rat.cast_div,Rat.cast_neg,Rat.cast_add,Rat.cast_one,hm]
  let a := max (x.1:ℝ) 0
  have ha : 0 ≤ a := le_max_right _ _
  have hd : 0 < 1+a := by linarith
  have hr := abs_real_inner_le_norm (u-value f x) f.H
  have hv := abs_real_inner_le_norm (u-value f x) f.V
  rw [inner_sub_left,show ⟪value f x,f.H⟫_ℝ = (x.1:ℝ) from f.coord_h _ _,f.h_unit,mul_one] at hr
  rw [inner_sub_left,show ⟪value f x,f.V⟫_ℝ = (x.2:ℝ) from f.coord_v _ _,f.v_unit,mul_one] at hv
  have hc : |⟪u,f.H⟫_ℝ - a| ≤ ‖u-value f x‖ := by
    rcases le_total (x.1:ℝ) 0 with h|h
    · rw [show a = 0 from max_eq_right h,sub_zero,abs_of_nonneg hu]
      linarith [abs_le.mp hr]
    · rw [show a = (x.1:ℝ) from max_eq_left h]
      exact hr
  have he : (f.slope u - (slope x:ℝ)) * (1+a) =
      -((⟪u,f.V⟫_ℝ-(x.2:ℝ)) + f.slope u * (⟪u,f.H⟫_ℝ-a)) := by
    rw [hs,sub_mul,div_mul_cancel₀ _ hd.ne']
    linarith [f.slope_mul hu]
  calc
    _ ≤ |(f.slope u - (slope x:ℝ)) * (1+a)| := by
      rw [abs_mul,abs_of_pos hd]
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    _ ≤ |⟪u,f.V⟫_ℝ-(x.2:ℝ)| + |f.slope u * (⟪u,f.H⟫_ℝ-a)| := by
      rw [he,abs_neg]
      exact abs_add_le _ _
    _ ≤ ‖u-value f x‖ + 1*‖u-value f x‖ := by
      rw [abs_mul]
      exact add_le_add hv (mul_le_mul (f.slope_abs hu hn) hc (abs_nonneg _) zero_le_one)
    _ = _ := by ring

variable [CompleteSpace E] {S : ℤ → Data} {T : ℤ → Site E}

theorem velocity_error {a : Vec} {b : E}
    (h : ∀ i, Represents f (S i) (T i)) (hr : |(r:ℝ)| ≤ (1:ℝ)/1024)
    (ha : value f a = b) (hb : 1 ≤ ‖b‖) (n : ℕ) (i : ℤ) :
    ‖dir (chord (r:ℝ) b (normals T hr i) 0) - value f (velocity S r n a i)‖ ≤
      precision n / 2 := by
  have hz : ‖(0:E)-value f 0‖ ≤ precision (n+3) := by
    simpa using (precision_pos (n+3)).le
  have he := leg_error hr ha hb ((normals_solve T hr).bound i) (by simp : ‖(0:E)‖ ≤ 1)
    (show ‖normals T hr i - value f (approximate S r (n+3) i)‖ ≤ precision (n+3)
      from approximate_error h hr (n+3) i) hz (n+3)
  refine he.trans ?_
  rw [show precision (n+3) = precision n / 8 by
    rw [precision, precision, pow_add]
    ring]
  linarith [precision_pos n]

end
end Billiards.Optics.Rational
