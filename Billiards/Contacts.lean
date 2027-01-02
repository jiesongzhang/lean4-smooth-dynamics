module

public import Billiards.CapWall
public import Billiards.EntropyGraphs

/-! # Exact contacts of the implicit oval -/

@[expose] public section
noncomputable section
namespace Billiards.Rounding
open Real Set Optics Entropy
open scoped ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : Frame E} {ρ : ℝ} {p : E} (L R C : Wall)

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

theorem circle_coordinates (full : Full f) (u : E) (hu : ‖u‖ = 1) :
    X f u ^ 2 + Y f u ^ 2 = 1 := by
  have h : ⟪X f u • f.H + Y f u • f.V,u⟫_ℝ = 1 := by
    rw [show X f u • f.H + Y f u • f.V = u from (full u).symm,
      real_inner_self_eq_norm_sq,hu,one_pow]
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_comm u f.H,
    real_inner_comm u f.V] at h
  simpa only [X,Y,pow_two] using h

theorem circular_patch (hr : 0 < ρ) (hs : ρ ≤ 1/1024) {x y : ℝ}
    (h : x^2 + y^2 = 1) (hy : Real.sqrt 3/2 < y) :
    |ρ*x| ≤ 1/20 ∧ |1+ρ*y| ≤ 11/10 ∧
    (cap_arc hr hs).wall.g (ρ*x) = -(1+ρ*y) := by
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
    rw [(cap_arc hr hs).exact_on hxs,cap,
      show ρ^2-(ρ*x)^2 = (ρ*y)^2 by linear_combination -(ρ^2)*h,Real.sqrt_sq (by positivity)]
    ring

theorem cap_level (full : Full f) (hr : 0 < ρ) (hs : ρ ≤ 1/1024) (i : ℤ)
    (u : E) (hu : ‖u‖ = 1) (hy : Real.sqrt 3/2 < ⟪(f.vertical.alt i).vec,u⟫_ℝ) :
    field f L R (cap_arc hr hs).wall ((f.vertical.alt i).vec + ρ • u) = 1 := by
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

end Billiards.Rounding
