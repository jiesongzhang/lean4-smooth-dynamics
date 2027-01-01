/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.FourierSlices
import Mathlib.Tactic.Ring

/-!
# The two-copy obstruction

The scalar identity `f x * f y = a x y - b y x` is obtained by testing
the central tensor against the same coordinate in both factors. On the
frequency diagonal the transform of the left side is a square. Both
terms on the right have rapid diagonal decay, with opposite variables
used for integration by parts.
-/

@[expose] public section

open MeasureTheory Function Filter Set Module
open scoped RealInnerProductSpace FourierTransform ContDiff Topology

namespace SmoothDynamics.RankOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

noncomputable section

def diagonalPhase (ξ x : E) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I))

def diagonalTwist (a : E → E → ℂ) (ξ : E) (z : E × E) : ℂ :=
  diagonalPhase ξ z.1 * (diagonalPhase ξ z.2 * a z.1 z.2)

/-- The Fourier transform of a function of two variables at `(ξ, ξ)`. -/
def diagonalFourier (a : E → E → ℂ) (ξ : E) : ℂ :=
  ∫ z, diagonalTwist a ξ z ∂(volume.prod volume)

private theorem phase_formula (f : E → ℂ) (ξ : E) :
    𝓕 f ξ = ∫ x, diagonalPhase ξ x * f x := Real.fourier_eq' _ _

namespace FourierSlices

variable {a : E → E → ℂ} {K : Set E} (h : FourierSlices a K)
include h

private theorem integrable_twist (ξ : E) :
    Integrable (diagonalTwist a ξ) (volume.prod volume) := by
  have hc : Continuous (diagonalTwist a ξ) := by
    have hφ : Continuous (diagonalPhase ξ) := by unfold diagonalPhase; fun_prop
    exact (hφ.comp continuous_fst).mul ((hφ.comp continuous_snd).mul h.continuous)
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (h.compact.prod h.compact) ?_)
  intro z hz
  apply h.support
  intro he
  exact hz (by simp only [diagonalTwist, he, mul_zero])

private theorem diagonal_eq (ξ : E) :
    diagonalFourier a ξ = ∫ x, diagonalPhase ξ x * 𝓕 (a x) ξ := by
  rw [diagonalFourier, integral_prod _ (h.integrable_twist ξ)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [diagonalTwist, phase_formula, integral_const_mul]

/-- At the diagonal frequency, integration in either variable gives
decay to every order. Here the smooth variable is the second one. -/
theorem diagonal_decay (n : ℕ) :
    ∃ C : ℝ, ∀ ξ, ‖ξ‖ ^ n * ‖diagonalFourier a ξ‖ ≤ C := by
  obtain ⟨D, hd⟩ := h.decay n
  refine ⟨D * volume.real K, fun ξ ↦ ?_⟩
  rw [h.diagonal_eq, ← Real.norm_of_nonneg (pow_nonneg (norm_nonneg ξ) n),
    ← norm_smul, ← integral_smul]
  have hz : ∀ x, x ∉ K → ‖ξ‖ ^ n • (diagonalPhase ξ x * 𝓕 (a x) ξ) = 0 := by
    intro x hx
    have he : a x = 0 := by
      funext y
      exact by_contra fun hn ↦ hx (h.support x y hn).1
    simp [he, phase_formula]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine norm_setIntegral_le_of_norm_le_const h.compact.measure_lt_top (fun x _ ↦ ?_)
  rw [norm_smul, norm_mul, Real.norm_of_nonneg (by positivity)]
  simp only [diagonalPhase, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact hd x ξ

end FourierSlices

variable {a b : E → E → ℂ} {K L : Set E} {f : E → ℂ}

/-- Opposite directions of regularity can be used together on the
frequency diagonal because interchanging the variables fixes it. -/
theorem square_fourier_eq (ha : FourierSlices a K) (hb : FourierSlices b L)
    (hid : ∀ x y, f x * f y = a x y - b y x) (ξ : E) :
    𝓕 f ξ ^ 2 = diagonalFourier a ξ - diagonalFourier b ξ := by
  rw [phase_formula, pow_two, ← integral_prod_mul, diagonalFourier, diagonalFourier,
    ← integral_prod_swap (diagonalTwist b ξ)]
  erw [← integral_sub (ha.integrable_twist ξ) (hb.integrable_twist ξ).swap]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  change diagonalPhase ξ z.1 * f z.1 * (diagonalPhase ξ z.2 * f z.2) =
    diagonalTwist a ξ z - diagonalTwist b ξ z.swap
  simp only [diagonalTwist, Prod.fst_swap, Prod.snd_swap]
  calc
    _ = diagonalPhase ξ z.1 * diagonalPhase ξ z.2 * (f z.1 * f z.2) := by ring
    _ = _ := by rw [hid]; ring

/-- At order `n` for the single factor, use order `2*n` for the
two functions of two variables. -/
theorem rapidFourier_of_two_copies (ha : FourierSlices a K) (hb : FourierSlices b L)
    (hid : ∀ x y, f x * f y = a x y - b y x) : RapidFourier f := by
  intro n
  obtain ⟨C, hc⟩ := ha.diagonal_decay (n * 2)
  obtain ⟨D, hd⟩ := hb.diagonal_decay (n * 2)
  refine ⟨Real.sqrt (C + D), fun ξ ↦ Real.le_sqrt_of_sq_le ?_⟩
  rw [mul_pow, ← pow_mul, ← norm_pow, square_fourier_eq ha hb hid]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity :
    0 ≤ ‖ξ‖ ^ (n * 2))).trans ?_
  rw [mul_add]
  exact add_le_add (hc ξ) (hd ξ)

/-- The analytic step in the two-copy example. Continuity of the
unknown function suffices. The identity itself implies compact support. -/
theorem smooth_of_two_copies (ha : FourierSlices a K) (hb : FourierSlices b L)
    (hc : Continuous f) (hid : ∀ x y, f x * f y = a x y - b y x) :
    ContDiff ℝ ∞ f := by
  refine (rapidFourier_of_two_copies ha hb hid).smooth
    (hc.integrable_of_hasCompactSupport ?_) hc
  refine HasCompactSupport.of_support_subset_isCompact (ha.compact.union hb.compact) ?_
  intro x hx
  by_contra hn
  have h1 : a x x = 0 := by_contra fun he ↦ hn (Or.inl (ha.support x x he).1)
  have h2 : b x x = 0 := by_contra fun he ↦ hn (Or.inr (hb.support x x he).1)
  exact mul_ne_zero hx hx (by rw [hid, h1, h2, sub_zero])

end

end SmoothDynamics.RankOne
