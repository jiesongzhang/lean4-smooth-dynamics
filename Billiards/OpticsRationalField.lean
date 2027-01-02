module

public import Billiards.OpticsRationalSlope

@[expose] public section

/-!
# Certified rational evaluation of both side vector fields

The real geometry and the executable data agree on rational coordinates.
The error is at most 2^(-n) simultaneously in both slope components.
-/

noncomputable section

namespace Billiards.Optics.Rational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Frame E} {r : ℚ} {x y : Vec}

theorem diameter_value (f : Frame E) : value f diameter = f.vertical.diam := by
  simp [diameter,value,Frame.coord,Frame.vertical,Axis.diam]

theorem neg_diameter_value (f : Frame E) : value f (-diameter) = f.vertical.opp.diam := by
  rw [value_neg,diameter_value,Axis.diam,Axis.diam,Axis.opp_vec,smul_neg]

theorem up_rep (f : Frame E) : Represents f up f.vertical.core :=
  ⟨diameter_value f,diameter_value f,rfl,rfl⟩

theorem down_rep (f : Frame E) : Represents f down f.vertical.opp.core :=
  ⟨neg_diameter_value f,neg_diameter_value f,rfl,rfl⟩

theorem core_rep (f : Frame E) (i : ℤ) : Represents f (core i) (f.vertical.infinite i) := by
  by_cases hi : i%2 = 0
  · simpa [core,Axis.infinite,Axis.alt,hi] using up_rep f
  · simpa [core,Axis.infinite,Axis.alt,hi] using down_rep f

variable (f : Frame E) (h : box (pair x) (pair y))

def ports (f : Frame E) (x y : Vec) (h : box (pair x) (pair y)) :=
  f.points (pair x) (pair y) h

theorem start_value :
    value f (startChord x y) = f.vertical.vec - (ports f x y h).A.pt := by
  change f.coord ((-x.1:ℚ):ℝ) ((1-y.1:ℚ):ℝ) = f.V - f.coord (x.1:ℝ) (y.1:ℝ)
  push_cast
  rw [Frame.coord,Frame.coord,neg_smul,sub_smul,one_smul]
  abel

theorem end_value :
    value f (endChord x y) = f.vertical.opp.vec - (ports f x y h).B.pt := by
  change f.coord ((-x.2:ℚ):ℝ) ((-1-y.2:ℚ):ℝ) = -f.V - f.coord (x.2:ℝ) (y.2:ℝ)
  push_cast
  rw [Frame.coord,Frame.coord,neg_smul,sub_smul,neg_smul,one_smul]
  abel

theorem start_rep :
    Represents f (start (startChord x y)) (ports f x y h).A.start :=
  ⟨start_value f h,diameter_value f,rfl,rfl⟩

theorem finish_rep :
    Represents f (finish (endChord x y)) (ports f x y h).B.finish :=
  ⟨neg_diameter_value f,end_value f h,rfl,rfl⟩

theorem left_rep (i : ℤ) :
    Represents f (leftPlan (startChord x y) i) ((ports f x y h).A.leftHalf i) := by
  by_cases hi : i = 0
  · simpa [leftPlan,Endpoint.leftHalf,hi] using start_rep f h
  · simpa [leftPlan,Endpoint.leftHalf,hi] using core_rep f i

theorem right_rep (i : ℤ) :
    Represents f (rightPlan (endChord x y) i) ((ports f x y h).B.rightHalf i) := by
  by_cases hi : i = 0
  · simpa [rightPlan,Endpoint.rightHalf,hi] using finish_rep f h
  · by_cases he : i%2 = 0
    · simpa [rightPlan,Endpoint.rightHalf,hi,Axis.infinite,Axis.alt,he] using down_rep f
    · simpa [rightPlan,Endpoint.rightHalf,hi,Axis.infinite,Axis.alt,he] using up_rep f

theorem finite_rep (d : ℕ) (i : ℤ) :
    Represents f (finitePlan (startChord x y) (endChord x y) d i)
      ((ports f x y h).A.segment (ports f x y h).B d i) := by
  by_cases hi : i = 0
  · simpa [finitePlan,Endpoint.segment,hi] using start_rep f h
  · by_cases hj : i = (d:ℤ)
    · rw [finitePlan,Endpoint.segment,ite_eq_right hi,ite_eq_right hi,ite_eq_left hj,ite_eq_left hj]
      exact finish_rep f h
    · simpa [finitePlan,Endpoint.segment,hi,hj] using core_rep f i

variable [CompleteSpace E] (hr : |(r:ℝ)| ≤ (1:ℝ)/1024)

include h in
theorem finite_error (d n : ℕ) :
    ‖f.finiteField hr d (pair x) (pair y) - pair (finite d r n x y)‖ ≤ precision n := by
  let p := ports f x y h
  let S := finitePlan (startChord x y) (endChord x y) d
  have hu : ‖p.u hr d - value f (velocity S r n (startChord x y) 0)‖ ≤ precision n/2 :=
    velocity_error (finite_rep f h d) hr (start_value f h) p.A.length n 0
  have hw : ‖p.w hr d - value f (-velocity S r n (endChord x y) d)‖ ≤ precision n/2 := by
    rw [Frame.Ports.w,value_neg,neg_sub_neg,norm_sub_rev]
    exact velocity_error (finite_rep f h d) hr (end_value f h) p.B.length n d
  have hl := slope_error (p.u_forward hr d) (p.u_unit hr d).le
    (velocity S r n (startChord x y) 0)
  have hv := slope_error (p.w_forward hr d) (p.w_unit hr d).le
    (-velocity S r n (endChord x y) d)
  rw [Frame.finiteField,f.field_in _ h,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (hl.trans (by linarith)) (hv.trans (by linarith))

include h in
theorem limit_error (n : ℕ) :
    ‖f.refField hr (pair x) (pair y) - pair (limit r n x y)‖ ≤ precision n := by
  let p := ports f x y h
  let S := leftPlan (startChord x y)
  let T := rightPlan (endChord x y)
  have hu : ‖p.A.uLimit hr - value f (velocity S r n (startChord x y) 0)‖ ≤ precision n/2 :=
    velocity_error (left_rep f h) hr (start_value f h) p.A.length n 0
  have hw : ‖p.B.wLimit hr - value f (-velocity T r n (endChord x y) 0)‖ ≤ precision n/2 := by
    rw [Endpoint.wLimit,value_neg,neg_sub_neg,norm_sub_rev]
    exact velocity_error (right_rep f h) hr (end_value f h) p.B.length n 0
  have ha : ‖p.A.uLimit hr‖ ≤ 1 := norm_dir_le _
  have hb : ‖p.B.wLimit hr‖ ≤ 1 := by rw [Endpoint.wLimit,norm_neg]; exact norm_dir_le _
  have hl := slope_error (p.upper_forward hr ((normals_solve p.A.leftHalf hr).bound 0)) ha
    (velocity S r n (startChord x y) 0)
  have hv := slope_error (p.lower_forward hr ((normals_solve p.B.rightHalf hr).bound 0)) hb
    (-velocity T r n (endChord x y) 0)
  rw [Frame.refField,f.field_in _ h,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (hl.trans ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring))) (hv.trans ((mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)))

end Billiards.Optics.Rational
