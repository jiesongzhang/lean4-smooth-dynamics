import RenormalisationCLT.Pesin.Maldonado.Basic

/-!
# Nonautonomous chart maps at a spectral gap

The bounds are on the two diagonal blocks of the derivative at zero.
The slow bound is allowed to have positive exponent. No foliation or
holonomy estimate enters the definition.
-/

open Set Metric Filter MeasureTheory
open scoped ContDiff NNReal
open RenormalisationCLT.Pesin.Maldonado

noncomputable section

namespace SmoothDynamics.Pesin

variable {du ds : ℕ} {a b K δ σ : ℝ}

/-- Globally extended chart steps with uniform bounds along one orbit. -/
structure GapSequence (du ds : ℕ) (a b K δ : ℝ) where
  F : ℤ → Coord du ds ≃ₜ Coord du ds
  β : ℝ
  β_pos : 0 < β
  β_le : β ≤ 1
  K_one : 1 ≤ K
  δ_pos : 0 < δ
  smooth : ∀ i, ContDiff ℝ 1 (F i : Coord du ds → Coord du ds)
  inverse : ∀ i, ContDiff ℝ 1 ((F i).symm : Coord du ds → Coord du ds)
  zero : ∀ i, F i 0 = 0
  norm : ∀ i, ‖fderiv ℝ (F i) 0‖ ≤ K
  norm_inv : ∀ i, ‖fderiv ℝ (F i).symm 0‖ ≤ K
  fast : ∀ i (u : Eu du), (fderiv ℝ (F i) 0 (u, 0)).2 = 0 ∧
    Real.exp a * ‖u‖ ≤ ‖(fderiv ℝ (F i) 0 (u, 0)).1‖
  slow : ∀ i (v : Eu ds), (fderiv ℝ (F i) 0 (0, v)).1 = 0 ∧
    ‖(fderiv ℝ (F i) 0 (0, v)).2‖ ≤ Real.exp b * ‖v‖
  lip : ∀ i, LipschitzWith δ.toNNReal (fun p => F i p - fderiv ℝ (F i) 0 p)
  lip_inv : ∀ i, LipschitzWith δ.toNNReal
    (fun p => (F i).symm p - fderiv ℝ (F i).symm 0 p)
  holder : ∀ i p q, ‖fderiv ℝ (F i) p - fderiv ℝ (F i) q‖ ≤ δ * ‖p - q‖ ^ β

end SmoothDynamics.Pesin
