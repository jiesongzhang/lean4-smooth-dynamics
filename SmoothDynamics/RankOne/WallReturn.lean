/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.PeriodicLeaf
import Mathlib.Tactic.Choose

/-!
# The smooth wall projection at a periodic center

The return is given in coordinates on its stable leaf. The test for
smoothness refers only to the original maps and to estimates on the
logarithmic model. All Taylor data are constructed internally.
-/

@[expose] public section

open Function Filter Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {θ : ℝ}

/-- The element of the centralizer used at each step may vary with n.
The hypotheses do not include any estimate on its derivatives. -/
theorem smooth_wall_of_contracting_return (f : E ≃ₜ E)
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm) (hf0 : f 0 = 0)
    (ha : ∀ x, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 0)) (hc : ‖fderiv ℝ f 0‖ < 1)
    (A : X → X) (h : X ≃ₜ Y) (h0 : h 0 = 0) (hA : A 0 = 0)
    (i : Y → E) (b : E → Y) (hi0 : i 0 = 0)
    (his : ContDiffAt ℝ ∞ i 0) (hbs : ContDiffAt ℝ ∞ b 0)
    (hbi : ∀ᶠ z in 𝓝 (0 : Y), b (i z) = z)
    (hconj : Semiconj (i ∘ h) A f)
    {B q L r : ℝ} (hB : 0 ≤ B) (hq : 0 < q) (hq' : q < 1)
    (hdec : ∀ n x y, ‖A^[n] x - A^[n] y‖ ≤ B * q ^ n * ‖x - y‖)
    (hr : 0 < r) (hL : 0 ≤ L) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hl : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖i (h x) - i (h y)‖ ≤ L * ‖x - y‖ ^ θ)
    (π : X → X) (hp : ContinuousAt π 0) (hp0 : π 0 = 0)
    (D : ℕ → X ≃ X) (k : ℕ → E ≃ₜ E)
    (hs : ∀ n, ContDiff ℝ ∞ (k n)) (hi : ∀ n, ContDiff ℝ ∞ (k n).symm)
    (hh : ∀ n, Semiconj (i ∘ h) (D n) (k n))
    (hk : ∀ n, Semiconj (k n) f f)
    (hcomm : ∀ n x, D n (π x) = π (D n x))
    (e : ℕ) (hend : ∀ x, ∃ M : ℝ, 0 ≤ M ∧ ∀ n,
      ‖D n (π x)‖ + ‖(D n).symm (π x)‖ ≤ M * (1 + (n : ℝ)) ^ e)
    (hfast : ∀ x, ∃ C t : ℝ, 0 ≤ C ∧ 0 ≤ t ∧ t < 1 ∧
      ∀ n, ‖D n x - D n (π x)‖ ≤ C * t ^ n) :
    ContDiffAt ℝ ∞ (transportRetraction h π) 0 := by
  obtain ⟨d, c, U, T, u, hj, hk'⟩ := exists_return_data f hf hfi hf0 ha hc
  let : FiniteDimensional ℝ U := FiniteDimensional.trans ℝ ℂ U
  choose S hS hg hv using fun n : ℕ ↦ hk' (k n) (hs n) (hi n) (hk n)
  exact smooth_wall_of_finite_jets hj A h h0 hA i b hi0 his hbs hbi hconj hB hq hq' hdec
    hr hL hθ hθ' hl π hp hp0 D (fun n ↦ (k n : E → E)) S hh hk hS
    (fun n ↦ Eventually.of_forall fun _ ↦ (hg n).contDiffAt) hv hcomm e hend hfast

end SmoothDynamics.RankOne
