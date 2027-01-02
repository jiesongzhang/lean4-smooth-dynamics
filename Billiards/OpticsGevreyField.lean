module

public import Billiards.OpticsGevreyMaximum
public import Billiards.OpticsGevreyWall
public import Billiards.Completion

/-! # A second defining function using the simultaneous transition -/

@[expose] public section
noncomputable section
namespace Billiards.Optics.Gevrey.Seal
open Real Set Rounding
open scoped ContDiff InnerProductSpace

open Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def field (f : Frame E) (L R C : Wall) (p : E) :=
  merge (exp (L.g (Y f p) - X f p)) (exp (R.g (Y f p) + X f p))
    (exp (C.g (X f p) - Y f p)) (exp (C.g (X f p) + Y f p))

variable {f : Frame E} (full : Full f) (L R C : Wall)

theorem origin (f : Frame E) : field f L R C 0 < 1 := by
  simp only [field,X,Y,inner_zero_left,sub_zero,add_zero]
  have h : |(0:ℝ)| ≤ 11/10 := by norm_num
  apply merge_lt <;> linarith [L.upper _ h,R.upper _ h,C.upper _ h]

include full

theorem bounded (p : E) (hp : field f L R C p ≤ 1) : ‖p‖ ≤ 9 := by
  unfold field at hp
  have hh := (merge_lower _ _ _ _).trans hp
  simp only [max_le_iff,exp_le_one_iff] at hh
  have hx : |X f p| ≤ 11/10 + 3/4*|Y f p| := by
    apply abs_le.mpr
    constructor <;> linarith [L.lower (Y f p),R.lower (Y f p),hh.1.1,hh.1.2]
  have hy : |Y f p| ≤ 11/10 + 3/4*|X f p| := by
    apply abs_le.mpr
    constructor <;> linarith [C.lower (X f p),hh.2.1,hh.2.2]
  have hn : ‖p‖ ≤ |X f p| + |Y f p| := by
    calc
      _ = ‖X f p • f.H + Y f p • f.V‖ := congrArg norm (full p)
      _ ≤ _ := by
        apply (norm_add_le _ _).trans
        rw [norm_smul,norm_smul,f.h_unit,f.v_unit,Real.norm_eq_abs,Real.norm_eq_abs]
        simp
  linarith

theorem field_positive : Positive (field f L R C) := by
  have hx : ContDiff ℝ ∞ (X f) := by
    rw [show X f = ⇑(innerSL ℝ f.H) from funext fun p ↦ real_inner_comm f.H p]
    exact (innerSL ℝ f.H).contDiff
  have hy : ContDiff ℝ ∞ (Y f) := by
    rw [show Y f = ⇑(innerSL ℝ f.V) from funext fun p ↦ real_inner_comm f.V p]
    exact (innerSL ℝ f.V).contDiff
  have lx (p v : E) (t : ℝ) : X f (p+t • v) = X f p + t*X f v := by
    simp only [X,inner_add_left,real_inner_smul_left]
  have ly (p v : E) (t : ℝ) : Y f (p+t • v) = Y f p + t*Y f v := by
    simp only [Y,inner_add_left,real_inner_smul_left]
  have nx (p v : E) (t : ℝ) : -X f (p+t • v) = -X f p + t*(-X f v) := by rw [lx]; ring
  have ny (p v : E) (t : ℝ) : -Y f (p+t • v) = -Y f p + t*(-Y f v) := by rw [ly]; ring
  have hn (v : E) (hv : v ≠ 0) : X f v ≠ 0 ∨ Y f v ≠ 0 := by
    by_contra! hh
    exact hv ((full v).trans (by change X f v • f.H + Y f v • f.V = 0; simp [hh]))
  have hL := wall_pos L (Y f) (fun p ↦ -X f p) hy hx.neg ly nx
    (fun v hv ↦ (hn v hv).symm.imp_right (fun h ↦ neg_ne_zero.mpr h))
  have hR := wall_pos R (Y f) (X f) hy hx ly lx (fun v hv ↦ (hn v hv).symm)
  have hB := wall_pos C (X f) (fun p ↦ -Y f p) hx hy.neg lx ny
    (fun v hv ↦ (hn v hv).imp_right (fun h ↦ neg_ne_zero.mpr h))
  have hT := wall_pos C (X f) (Y f) hx hy lx ly hn
  unfold field merge
  simp only [sub_eq_add_neg]
  exact mix gap_pos (mix gap_pos hL hR) (mix gap_pos hB hT)


omit full

variable {ρ : ℝ} {p : E}

theorem side_contact (hx : |X f p| ≤ 11/10) (hy : |Y f p| ≤ 1/20)
    (he : X f p = L.g (Y f p) ∨ X f p = -R.g (Y f p)) :
    field f L R C p = 1 := by
  have hl := L.upper (Y f p) (by linarith)
  have hr := R.upper (Y f p) (by linarith)
  have hc := C.upper _ hx
  obtain ⟨ha,hb⟩ := abs_le.mp hy
  apply merge_one
  rcases he with h|h
  · left
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · right; left
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem cap_contact (hx : |X f p| ≤ 1/20) (hy : |Y f p| ≤ 11/10)
    (he : Y f p = C.g (X f p) ∨ Y f p = -C.g (X f p)) :
    field f L R C p = 1 := by
  have hl := L.upper _ hy
  have hr := R.upper _ hy
  have hc := C.upper (X f p) (by linarith)
  obtain ⟨ha,hb⟩ := abs_le.mp hx
  apply merge_one
  right; right
  rcases he with h|h
  · left
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · right
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem circular_patch (hr : 0 < ρ) (hs : ρ ≤ 1/1024) {x y : ℝ}
    (h : x^2 + y^2 = 1) (hy : Real.sqrt 3/2 < y) :
    |ρ*x| ≤ 1/20 ∧ |1+ρ*y| ≤ 11/10 ∧
    (wall (cap_arc hr hs)).g (ρ*x) = -(1+ρ*y) := by
  have hy' : 0 < y := lt_trans (by positivity) hy
  have hy₁ : y ≤ 1 := by nlinarith [sq_nonneg x]
  have hx : |x| ≤ 1/2 := by
    have he := pow_le_pow_left₀ (by positivity) hy.le 2
    rw [div_pow,Real.sq_sqrt (by norm_num)] at he
    rw [abs_le]
    constructor <;> nlinarith
  have hxs : |ρ*x| ≤ ρ/2 := by
    rw [abs_mul,abs_of_pos hr]
    linarith [mul_le_mul_of_nonneg_left hx hr.le]
  refine ⟨by linarith,?_,?_⟩
  · rw [abs_of_pos (by positivity : 0 < 1+ρ*y)]
    linarith [mul_le_of_le_one_right hr.le hy₁]
  · change extendGraph (capCollar hr) (cap ρ) (ρ*x) = _
    rw [exact_on (cap_arc hr hs) hxs,cap,
      show ρ^2-(ρ*x)^2 = (ρ*y)^2 by linear_combination -(ρ^2)*h,Real.sqrt_sq (by positivity)]
    ring

theorem cap_level (full : Full f) (hr : 0 < ρ) (hs : ρ ≤ 1/1024) (i : ℤ)
    (u : E) (hu : ‖u‖ = 1) (hy : Real.sqrt 3/2 < ⟪(f.vertical.alt i).vec,u⟫_ℝ) :
    field f L R (wall (cap_arc hr hs)) ((f.vertical.alt i).vec + ρ • u) = 1 := by
  have h := circle_coordinates full u hu
  have h₁ : ⟪f.V,f.H⟫_ℝ = 0 := (real_inner_comm _ _).trans f.orth
  have h₂ : ⟪f.V,f.V⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,f.v_unit,one_pow]
  have h₃ : ⟪f.V,u⟫_ℝ = Y f u := real_inner_comm _ _
  by_cases e : i % 2 = 0
  · have ev : (f.vertical.alt i).vec = f.V := by simp [Axis.alt,e,Frame.vertical]
    rw [ev,h₃] at hy
    obtain ⟨hx',hy',he⟩ := circular_patch hr hs h hy
    rw [ev]
    have hx₁ : X f (f.V + ρ • u) = ρ*X f u := by
      simp only [X,inner_add_left,real_inner_smul_left,h₁,zero_add]
    have hy₁ : Y f (f.V + ρ • u) = 1+ρ*Y f u := by
      simp only [Y,inner_add_left,real_inner_smul_left,h₂]
    apply cap_contact
    · rwa [hx₁]
    · rwa [hy₁]
    · exact Or.inr (by rw [hx₁,hy₁,he,neg_neg])
  · have ev : (f.vertical.alt i).vec = -f.V := by simp [Axis.alt,e,Axis.opp,Frame.vertical]
    rw [ev,inner_neg_left,h₃] at hy
    have h' : X f u ^ 2 + (-Y f u)^2 = 1 := by rw [neg_sq,h]
    obtain ⟨hx',hy',he⟩ := circular_patch hr hs h' hy
    rw [ev]
    have hx₁ : X f (-f.V + ρ • u) = ρ*X f u := by
      simp only [X,inner_add_left,inner_neg_left,real_inner_smul_left,h₁,neg_zero,zero_add]
    have hy₁ : Y f (-f.V + ρ • u) = -(1+ρ*(-Y f u)) := by
      simp only [Y,inner_add_left,inner_neg_left,real_inner_smul_left,h₂]; ring
    apply cap_contact
    · rwa [hx₁]
    · rwa [hy₁,abs_neg]
    · exact Or.inl (by rw [hx₁,hy₁,he])

end Billiards.Optics.Gevrey.Seal
