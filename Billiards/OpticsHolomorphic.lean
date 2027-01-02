module

public import Billiards.OpticsComplexODE
public import Billiards.OpticsCauchy

@[expose] public section

/-!
# The analytic estimate for paired beams

This file starts from two holomorphic slope fields on the same product
neighborhood. They need not be independent of the parameter. We solve both
ODEs with the same initial value and prove all-order estimates for the
difference of the two sides in physical coordinates. Existence of
holomorphic extensions of concrete billiard data is a separate question.
-/

noncomputable section

namespace Billiards.Optics

abbrev CPair := ℂ × ℂ

def scaleField (F : ℂ → CPair → CPair) (r s : ℝ) (z : ℂ) (x : CPair) : CPair :=
  ((r:ℂ),(s:ℂ)) * F z x

structure SlopeField (F : ℂ → CPair → CPair) (x₀ : CPair) (R L : ℝ) : Prop where
  hol : ∀ z ∈ disk, ∀ x, ‖x - x₀‖ ≤ R → DifferentiableAt ℂ (Function.uncurry F) (z,x)
  bound : ∀ z ∈ disk, ∀ x, ‖x - x₀‖ ≤ R → ‖F z x‖ ≤ L
  lip : ∀ z ∈ disk, ∀ x y, ‖x - x₀‖ ≤ R → ‖y - x₀‖ ≤ R →
    ‖F z x - F z y‖ ≤ L * ‖x-y‖

variable {F G : ℂ → CPair → CPair} {x₀ : CPair} {R L r s η : ℝ}

theorem SlopeField.picard (h : SlopeField F x₀ R L)
    (hR : 0 ≤ R) (hr : 0 < r) (hs : 0 < s)
    (hsmall : L*(r+s) ≤ R/2) (hcontract : L*(r+s) ≤ (1:ℝ)/4) :
    DiskPicard (scaleField F r s) x₀ R := by
  have hnorm : ‖((r:ℂ),(s:ℂ))‖ ≤ r+s := by
    simp only [Prod.norm_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hs]
    exact max_le (by linarith) (by linarith)
  refine ⟨hR, ?_, ?_, ?_⟩
  · intro z hz x hx
    exact (h.hol z hz x hx).const_mul ((r:ℂ),(s:ℂ))
  · intro z hz x hx
    calc
      _ ≤ ‖((r:ℂ),(s:ℂ))‖ * ‖F z x‖ := norm_mul_le _ _
      _ ≤ (r+s) * L := mul_le_mul hnorm (h.bound z hz x hx) (norm_nonneg _) (by positivity)
      _ ≤ _ := by linarith
  · intro z hz x y hx hy
    unfold scaleField
    rw [← mul_sub]
    calc
      _ ≤ ‖((r:ℂ),(s:ℂ))‖ * ‖F z x - F z y‖ := norm_mul_le _ _
      _ ≤ (r+s) * (L * ‖x-y‖) :=
        mul_le_mul hnorm (h.lip z hz x y hx hy) (norm_nonneg _) (by positivity)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hcontract (norm_nonneg (x-y))]

/-- For two normalized solutions with the same initial value, transfer
the discrepancy of the unscaled vector fields to the two error ODEs. -/
theorem SlopeField.errors (hF : SlopeField F x₀ R L)
    (hL : 0 ≤ L) (hr : 0 < r) (hs : 0 < s)
    (hcl : ∀ z ∈ disk, ∀ x, ‖x-x₀‖ ≤ R → ‖F z x - G z x‖ ≤ L*η)
    {p q : ℂ → CPair} (hp : DiskCurve x₀ R p) (hq : DiskCurve x₀ R q)
    (hp' : ∀ z ∈ disk, HasDerivAt p (scaleField F r s z (p z)) z)
    (hq' : ∀ z ∈ disk, HasDerivAt q (scaleField G r s z (q z)) z) :
    DiskErrors (fun z => (p z).1 - (q z).1) (fun z => (p z).2 - (q z).2) L r s η := by
  have hdiff (z : ℂ) (hz : z ∈ disk) :
      ‖F z (p z) - G z (q z)‖ ≤
        L * (‖(p z).1 - (q z).1‖ + ‖(p z).2 - (q z).2‖ + η) := by
    have hpair : ‖p z - q z‖ ≤ ‖(p z).1 - (q z).1‖ + ‖(p z).2 - (q z).2‖ := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
    have hlip := hF.lip z hz _ _ (hp.range z hz) (hq.range z hz)
    have hnear := hcl z hz _ (hq.range z hz)
    linarith [norm_sub_le_norm_sub_add_norm_sub (F z (p z)) (F z (q z)) (G z (q z)),
      mul_le_mul_of_nonneg_left hpair hL]
  have hl (z : ℂ) (hz : z ∈ disk) : HasDerivAt (fun w => (p w).1 - (q w).1)
      ((r:ℂ)*(F z (p z)).1 - (r:ℂ)*(G z (q z)).1) z :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z (hp' z hz)).sub
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z (hq' z hz))
  have hu (z : ℂ) (hz : z ∈ disk) : HasDerivAt (fun w => (p w).2 - (q w).2)
      ((s:ℂ)*(F z (p z)).2 - (s:ℂ)*(G z (q z)).2) z :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z (hp' z hz)).sub
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z (hq' z hz))
  refine ⟨by simp [hp.init,hq.init], by simp [hp.init,hq.init],
    fun z hz => (hl z (disk_iff.mpr hz)).differentiableAt,
    fun z hz => (hu z (disk_iff.mpr hz)).differentiableAt, ?_, ?_⟩
  · intro z hz
    have hm := hdiff z (disk_iff.mpr hz)
    rw [Prod.norm_def] at hm
    rw [(hl z (disk_iff.mpr hz)).deriv, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    have hb := (max_le_iff.mp hm).1
    simp only [Prod.fst_sub] at hb
    linarith [mul_le_mul_of_nonneg_left hb hr.le]
  · intro z hz
    have hm := hdiff z (disk_iff.mpr hz)
    rw [Prod.norm_def] at hm
    rw [(hu z (disk_iff.mpr hz)).deriv, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs]
    have hb := (max_le_iff.mp hm).2
    simp only [Prod.snd_sub] at hb
    linarith [mul_le_mul_of_nonneg_left hb hs.le]

/-- Coupled existence and all-order estimates. If Lη bounds the field
discrepancy, each nth derivative costs only the width of its own beam. -/
theorem paired_holomorphic_estimate (hF : SlopeField F x₀ R L) (hG : SlopeField G x₀ R L)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hr : 0 < r) (hs : 0 < s) (hη : 0 ≤ η)
    (hsmall : L*(r+s) ≤ R/2) (hcontract : L*(r+s) ≤ (1:ℝ)/4)
    (hcl : ∀ z ∈ disk, ∀ x, ‖x-x₀‖ ≤ R → ‖F z x - G z x‖ ≤ L*η) :
    ∃ p q : ℂ → CPair, DiskCurve x₀ R p ∧ DiskCurve x₀ R q ∧
      (∀ z ∈ disk, HasDerivAt p (scaleField F r s z (p z)) z) ∧
      (∀ z ∈ disk, HasDerivAt q (scaleField G r s z (q z)) z) ∧
      ∀ (n : ℕ) (a b y z : ℂ), ‖y-a‖ ≤ 5*r/4 → ‖z-b‖ ≤ 5*s/4 →
        ‖iteratedDeriv n (unscale (fun w => (p w).1 - (q w).1) a r) y‖ ≤
          n.factorial * (4*L*r*η) / (r/2)^n ∧
        ‖iteratedDeriv n (unscale (fun w => (p w).2 - (q w).2) b s) z‖ ≤
          n.factorial * (4*L*s*η) / (s/2)^n := by
  obtain ⟨p,hp,hp'⟩ := (hF.picard hR hr hs hsmall hcontract).exists_solution
  obtain ⟨q,hq,hq'⟩ := (hG.picard hR hr hs hsmall hcontract).exists_solution
  have he := hF.errors hL hr hs hcl hp hq hp' hq'
  refine ⟨p,q,hp,hq,hp',hq',?_⟩
  intro n a b y z hy hz
  exact he.derivative_bounds hL hr hs hη (by linarith) hy hz n

end Billiards.Optics
