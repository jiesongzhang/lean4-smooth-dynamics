import TheoremBBridge.VerticalTube
import TheoremBBridge.SpectrumVolumePure

/-!
# Finite backward orbit comparison

Only distances up to time n−1 are needed for the derivative bound
at time n. This permits a bootstrap on a whole center-unstable disk.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory
open RenormalisationCLT.Pesin InvariantGraphs LedrappierYoung.StrongArc

local notation "A" => 𝓘(ℝ, ℝ × ℝ)

namespace DiskContraction

section Products

variable {X : Type} {T : X ≃ X} {v : X → ℝ}

private theorem product_succ (n : ℕ) (x : X) :
    pastProduct T v (n+1) x =
      pastProduct T v n x * v (T.symm (T.symm^[n] x)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change pastProduct T v (n+1) (T.symm x) * v (T.symm x) =
      pastProduct T v n (T.symm x) * v (T.symm x) * v (T.symm (T.symm^[n+1] x))
    rw [ih, Function.iterate_succ_apply]
    ring

variable [MetricSpace X] {c δ : ℝ}

private theorem compare_past (hv : ∀ x, 0 < v x)
    (h : ∀ x y, dist x y ≤ δ → v (T.symm x) ≤ Real.exp (c/4) * v (T.symm y))
    (x y : X) (n : ℕ) (hxy : ∀ j < n, dist (T.symm^[j] x) (T.symm^[j] y) ≤ δ) :
    pastProduct T v n x ≤ Real.exp (c/4) ^ n * pastProduct T v n y := by
  induction n with
  | zero => simp [pastProduct]
  | succ n ih =>
    rw [product_succ, product_succ, pow_succ]
    exact (mul_le_mul (ih fun j hj => hxy j (Nat.lt_succ_of_lt hj))
      (h _ _ (hxy n (Nat.lt_succ_self n))) (hv _).le
      (mul_nonneg (by positivity) (pastProduct_pos T hv _ _).le)).trans_eq (by ring)

variable [CompactSpace X]

theorem product_bound (hi : Continuous T.symm) (hv : ∀ x, 0 < v x)
    (hc : 0 < c) (hvc : Continuous v) :
    ∃ δ > (0 : ℝ), ∀ k (x : X), x ∈ centerBlock T v c k →
      ∀ (y : X) (n : ℕ), (∀ j < n, dist (T.symm^[j] x) (T.symm^[j] y) ≤ δ) →
        1 ≤ (k : ℝ) * Real.exp (-(c/4) * n) * pastProduct T v n y := by
  have hu := CompactSpace.uniformContinuous_of_continuous
    ((hvc.comp hi).log (fun x => (hv _).ne'))
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp hu (c / 4) (by positivity)
  have h (x y : X) (hxy : dist x y ≤ δ/2) :
      v (T.symm x) ≤ Real.exp (c/4) * v (T.symm y) := by
    have hh := hd (hxy.trans_lt (half_lt_self hδ))
    rw [Real.dist_eq] at hh
    rw [← Real.log_le_log_iff (hv _) (mul_pos (Real.exp_pos _) (hv _)),
      Real.log_mul (Real.exp_pos _).ne' (hv _).ne', Real.log_exp]
    exact sub_le_iff_le_add.mp (abs_lt.mp hh).2.le
  refine ⟨δ/2, by positivity, fun k x hx y n hxy => ?_⟩
  apply (hx n).trans
  apply (mul_le_mul_of_nonneg_left (compare_past hv h x y n hxy)
    (show 0 ≤ (k : ℝ) * Real.exp (-(c/2)) ^ n by positivity)).trans_eq
  rw [← mul_assoc, mul_assoc (k : ℝ), ← mul_pow, ← Real.exp_add,
    show -(c / 2) + c / 4 = -(c / 4) by ring, ← Real.exp_nat_mul, mul_comm (n : ℝ)]

end Products

variable {M : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] {T : M ≃ M}
    {C U : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

theorem norm_mul_past (hU : InvariantTangentLine 3 T U)
    (hf : ContMDiff I(3) I(3) 1 T) (hi : ContMDiff I(3) I(3) 1 T.symm)
    {v : M → ℝ} (hp : ∀ y, 0 < v y) (hdom : ∀ y, v y ≤ lineExpansion 3 T U y)
    {y : M} {w : TangentSpace I(3) y} (hw : w ∈ U y) (n : ℕ) :
    ‖mfderiv I(3) I(3) (T.symm^[n]) y w‖ * pastProduct T v n y ≤ ‖w‖ := by
  have h := hU.inverse hf hi
  have hu (z : M) : lineExpansion 3 T.symm U z * v (T.symm z) ≤ 1 := by
    have he := hU.expansion_inverse hf hi (T.symm z)
    rw [T.apply_symm_apply] at he
    rw [he, inv_mul_le_iff₀ ((hp _).trans_le (hdom _)), mul_one]
    exact hdom _
  induction n with
  | zero =>
    rw [Function.iterate_zero, mfderiv_id, pastProduct, mul_one]
    exact le_rfl
  | succ n ih =>
    rw [product_succ, Function.iterate_succ', mfderiv_comp y (hi.mdifferentiable one_ne_zero _)
      ((hi.iterate n).mdifferentiable one_ne_zero _), ContinuousLinearMap.comp_apply,
      h.norm_eq _ (h.iterate_mem hi hw n)]
    refine le_trans ?_ ih
    rw [mul_comm (pastProduct T v n y), mul_mul_mul_comm]
    exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (pastProduct_pos T hp n y).le)
      (hu (T.symm^[n] y))

end DiskContraction
end
end LedrappierYoung.Vertical
