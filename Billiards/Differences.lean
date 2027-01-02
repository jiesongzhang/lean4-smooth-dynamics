module

public import Billiards.Rounding

/-!
# Constructive recovery of derivatives from point values

The k-fold forward difference is the k-th derivative at some point in
the sampling interval. An order-dependent derivative bound controls its
bias. The effect of numerical error in the samples is bounded separately.
-/

@[expose] public section
noncomputable section
namespace Billiards.Effective
open Set Rounding
open scoped ContDiff ENat

def diff (h : ℝ) (f : ℝ → ℝ) (x : ℝ) := (f (x+h) - f x) / h

def forward (h : ℝ) (f : ℝ → ℝ) (k : ℕ) := (diff h)^[k] f

theorem diff_smooth (h : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (diff h f) :=
  ((hf.comp (contDiff_id.add contDiff_const)).sub hf).div_const _

theorem diff_deriv (h : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    deriv (diff h f) = diff h (deriv f) := by
  funext x
  have hu := ((hf.differentiable (by simp)) (x+h)).hasDerivAt
  have hv := ((hf.differentiable (by simp)) x).hasDerivAt
  have ha := (hasDerivAt_id' x).add_const h
  exact (((hu.comp x ha).sub hv).div_const h).deriv.trans (by rw [mul_one]; rfl)

theorem deriv_diff (h : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    iteratedDeriv k (diff h f) = diff h (iteratedDeriv k f) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ',diff_deriv h hf]
    exact ih (show ContDiff ℝ ∞ (deriv f) from hf.deriv')

theorem mean {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : ℝ) :
    ∃ y ∈ Icc x (x+k*h), forward h f k x = iteratedDeriv k f y := by
  induction k generalizing f with
  | zero => exact ⟨x,by simp,by simp [forward]⟩
  | succ k ih =>
    obtain ⟨y,hy,he⟩ := ih (diff_smooth h hf)
    have hk : ContDiff ℝ ∞ (iteratedDeriv k f) :=
      by rw [iteratedDeriv_eq_iterate]; exact hf.iterate_deriv k
    have hd (t : ℝ) := (hk.differentiable (by simp) t).hasDerivAt
    obtain ⟨z,hz,hdz⟩ := variation hd (show y < y+h by linarith)
    refine ⟨z,⟨hy.1.trans hz.1.le,by push_cast; linarith [hy.2,hz.2]⟩,?_⟩
    change forward h (diff h f) k x = _
    rw [he,deriv_diff h hf,diff,hdz,iteratedDeriv_succ]
    field_simp
    <;> ring

theorem lip {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {B : ℝ}
    (hB : ∀ t, ‖deriv f t‖ ≤ B) (x y : ℝ) :
    ‖f y - f x‖ ≤ B * ‖y-x‖ := by
  apply (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hf.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt)
    (fun t _ ↦ hB t) (mem_univ x) (mem_univ y)

theorem bias {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) {B : ℝ} (hB : ∀ t, ‖iteratedDeriv (k+1) f t‖ ≤ B) (x : ℝ) :
    ‖forward h f k x - iteratedDeriv k f x‖ ≤ B * (k*h) := by
  obtain ⟨y,hy,he⟩ := mean hh hf k x
  rw [he]
  have hk : ContDiff ℝ ∞ (iteratedDeriv k f) := by rw [iteratedDeriv_eq_iterate]; exact hf.iterate_deriv k
  simp only [iteratedDeriv_succ] at hB
  refine (lip hk hB x y).trans (mul_le_mul_of_nonneg_left _ ((norm_nonneg _).trans (hB x)))
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hy.1)]
  linarith [hy.2]

end Billiards.Effective
