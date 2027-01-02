module

public import Billiards.Level
public import Billiards.SmoothMax
public import Billiards.EntropyTangent

/-!
# Rounding four extended graphs

Each wall has a strictly convex scalar defining function. Its values are
negative on a fixed central range, with a one-sided linear bound on the
whole line. These bounds give a common interior point, boundedness and
room for the other three walls at every optical point.
-/

@[expose] public section
noncomputable section
namespace Billiards.Rounding
open Real Optics Entropy
open scoped ContDiff InnerProductSpace

structure Wall where
  g : ℝ → ℝ
  smooth : ContDiff ℝ ∞ g
  second : ∀ t, 0 < deriv (deriv g) t
  upper : ∀ t, |t| ≤ 11/10 → g t ≤ -1/10
  lower : ∀ t, -11/10 - 3/4*|t| ≤ g t

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def X (f : Frame E) (p : E) := ⟪p,f.H⟫_ℝ
def Y (f : Frame E) (p : E) := ⟪p,f.V⟫_ℝ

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

omit full in
theorem wall_pos (W : Wall) (A B : E → ℝ) (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B)
    (hla : ∀ p v t, A (p+t • v) = A p + t*A v)
    (hlb : ∀ p v t, B (p+t • v) = B p + t*B v)
    (hn : ∀ v, v ≠ 0 → A v ≠ 0 ∨ B v ≠ 0) :
    Positive (fun p ↦ exp (W.g (A p) + B p)) where
  smooth := ((W.smooth.comp ha).add hb).exp
  second p v hv t := by
    have h : along (fun p ↦ exp (W.g (A p) + B p)) p v =
        graphLine W.g (A p) (A v) (B p) (B v) := by
      funext u
      simp only [along,graphLine,hla,hlb]
    rw [h]
    exact graph_pos W.smooth W.second _ _ _ _ _ (hn v hv)

theorem field_positive : Positive (field f L R C) := by
  have hx : ContDiff ℝ ∞ (X f) := by unfold X; fun_prop
  have hy : ContDiff ℝ ∞ (Y f) := by unfold Y; fun_prop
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
  exact (hL.mix gap_pos hR).mix gap_pos (hB.mix gap_pos hT)

end Billiards.Rounding
