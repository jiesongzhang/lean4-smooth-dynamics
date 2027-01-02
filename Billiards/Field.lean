module

public import Billiards.Walls
public import Billiards.Level

/-! # Positivity of the smooth defining function -/

@[expose] public section
noncomputable section
namespace Billiards.Rounding
open Real Optics Entropy
open scoped ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : Frame E} (full : Full f) (L R C : Wall)
include full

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
  exact (hL.mix gap_pos hR).mix gap_pos (hB.mix gap_pos hT)

end Billiards.Rounding
