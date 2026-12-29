import TheoremBBridge.CUHyperbolic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The spectral condition on integral automorphisms

For a two-dimensional unimodular integer matrix, the absence of spectrum
on the complex unit circle is equivalent to the trace test on the
coefficients of the block used in the perturbation theorem.
-/

open scoped ComplexConjugate

namespace LedrappierYoung.StrongArc.Cone.HyperbolicBlock

noncomputable section

local notation "GL₂" => Matrix.GeneralLinearGroup (Fin 2) ℤ

set_option maxHeartbeats 900000

/-- Usual spectral definition for the integral matrix acting on complex vectors. -/
def Spectral (A : GL₂) : Prop :=
  ∀ z ∈ spectrum ℂ (A.val.map (Int.cast : ℤ → ℂ)), ‖z‖ ≠ 1

theorem spectral_equation (A : GL₂) (z : ℂ) :
    z ∈ spectrum ℂ (A.val.map (Int.cast : ℤ → ℂ)) ↔
      z^2 - (A.val.trace : ℂ)*z + A.val.det = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff]
  simp [Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two,Matrix.algebraMap_eq_diagonal]
  ring_nf

private theorem unit_root {t d : ℤ} (hd : d = 1 ∨ d = -1) (ht : |t| ≤ 1+d) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z^2 - (t:ℂ)*z + d = 0 := by
  rcases hd with rfl | rfl
  · have h : |(t:ℝ)| ≤ 1 + (1:ℝ) := by exact_mod_cast ht
    have hn : 0 ≤ 1 - ((t:ℝ)/2)^2 := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp h
      nlinarith only [h₁,h₂]
    let y := Real.sqrt (1 - ((t:ℝ)/2)^2)
    have hy : y^2 = 1 - ((t:ℝ)/2)^2 := Real.sq_sqrt hn
    refine ⟨⟨(t:ℝ)/2,y⟩,?_,?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm,Complex.normSq_apply]
      change (t:ℝ)/2 * ((t:ℝ)/2) + y*y = (1:ℝ)^2
      nlinarith only [hy]
    apply Complex.ext <;> simp [pow_two] <;> nlinarith only [hy]
  · have ht' : t = 0 := by obtain ⟨_,_⟩ := abs_le.mp ht; omega
    exact ⟨1,norm_one,by simp [ht']⟩

private theorem trace_bound {t d : ℤ} (hd : d = 1 ∨ d = -1) {z : ℂ}
    (hz : ‖z‖ = 1) (he : z^2 - (t:ℂ)*z + d = 0) : |t| ≤ 1+d := by
  have hm : z * conj z = 1 := by rw [Complex.mul_conj',hz]; simp
  have h : z + (d:ℂ) * conj z = t := by
    calc
      _ = z * (z * conj z) + (d:ℂ) * conj z := by rw [hm,mul_one]
      _ = (z^2 - (t:ℂ)*z + d) * conj z + (t:ℂ) * (z * conj z) := by ring
      _ = _ := by rw [he,hm]; ring
  have hr := congrArg Complex.re h
  simp at hr
  have hpos : 0 ≤ 1 + (d:ℝ) := by rcases hd with rfl | rfl <;> norm_num
  have hb : |(t:ℝ)| ≤ 1 + (d:ℝ) := by
    rw [← hr, ← one_add_mul,abs_mul,abs_of_nonneg hpos]
    exact mul_le_of_le_one_right hpos ((Complex.abs_re_le_norm z).trans_eq hz)
  exact_mod_cast hb

theorem spectral_iff (A : GL₂) :
    Spectral A ↔ 1 + A.val.det < |A.val.trace| := by
  have hd : A.val.det = 1 ∨ A.val.det = -1 :=
    Int.isUnit_iff.mp (Matrix.isUnit_iff_isUnit_det _ |>.mp A.isUnit)
  constructor
  · intro h
    by_contra! hn
    obtain ⟨z,hz,he⟩ := unit_root hd hn
    exact h z ((spectral_equation A z).mpr he) hz
  intro h z he hz
  exact h.not_ge (trace_bound hd hz ((spectral_equation A z).mp he))

/-- The hyperbolic block induced by an arbitrary spectrally hyperbolic
element of the integral general linear group. -/
def ofGL (A : GL₂) (h : Spectral A) : HyperbolicBlock where
  a := A.val 0 0
  b := A.val 0 1
  c := A.val 1 0
  d := A.val 1 1
  unimodular := by
    rw [← Matrix.det_fin_two]
    exact Int.isUnit_iff.mp (Matrix.isUnit_iff_isUnit_det _ |>.mp A.isUnit)
  hyperbolic := by
    simpa [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two] using (spectral_iff A).mp h

def asGL (B : HyperbolicBlock) : GL₂ :=
  ((Matrix.isUnit_iff_isUnit_det !![B.a,B.b;B.c,B.d]).mpr
    (Int.isUnit_iff.mpr (by simpa [Matrix.det_fin_two] using B.unimodular))).unit

theorem asGL_spectral (B : HyperbolicBlock) : Spectral B.asGL := by
  rw [spectral_iff]
  change 1 + Matrix.det !![B.a,B.b;B.c,B.d] < |Matrix.trace !![B.a,B.b;B.c,B.d]|
  simpa [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two] using B.hyperbolic

/-- The block parameter enumerates exactly the spectrally hyperbolic matrices. -/
def glEquiv : HyperbolicBlock ≃ {A : GL₂ // Spectral A} where
  toFun B := ⟨B.asGL, B.asGL_spectral⟩
  invFun A := ofGL A.val A.property
  left_inv _ := rfl
  right_inv A := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

end
end LedrappierYoung.StrongArc.Cone.HyperbolicBlock
