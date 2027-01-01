/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CenterGerm
public import SmoothDynamics.RankOne.PeriodBounds
public import SmoothDynamics.RankOne.Chart

/-!
# From a germ at each periodic center to the family of projections

The pointwise jet argument gives smoothness at zero. The contraction
equation propagates this to the unit ball. Periodicity, absorption and
density give derivative bounds at every center, as well as continuity
of all plaque derivatives. The retraction identity supplies the local
charts for the two new plaques.
-/

@[expose] public section

open Function Filter Set Metric
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

universe u

variable {X : Type*} [MetricSpace X] {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : Set X} {σ : d → d} {v : X → E → F}
    {b : d → F → F} {c : d → E → E} {M q θ H : ℝ} {L : ℕ → ℝ}

/-- Use only smoothness at the origins of the dense periodic charts
for the unknown maps. The positive derivative bounds concern the given
source and target dynamics. -/
theorem dense_from_center_germs (hd : Dense d)
    (hp : ∀ i, ∃ p : ℕ, 0 < p ∧ σ^[p] i = i)
    (hcont : ∀ i x, x ∈ ball (0 : E) 1 → ContinuousAt (uncurry v) (i, x))
    (hg : ∀ i : d, ContDiffAt ℝ ∞ (v i.val) 0)
    (hq : 0 < q) (hq1 : q < 1) (hθ : 0 < θ) (hθ1 : θ < 1) (hH : 0 ≤ H)
    (hfix : ∀ i, c i 0 = 0)
    (hc : ∀ i, ∀ x ∈ ball 0 1, ContDiffAt ℝ ∞ (c i) x)
    (hfirst : ∀ i, ∀ x ∈ ball 0 1, ‖fderiv ℝ (c i) x‖ ≤ q)
    (hb : ∀ i, ∀ x ∈ ball 0 1, ContDiffAt ℝ ∞ (b i) (v (σ i).val (c i x)))
    (hb1 : ∀ i, ∀ x ∈ ball 0 1, ‖fderiv ℝ (b i) (v (σ i).val (c i x))‖ ≤ M)
    (hC : ∀ i, ∀ x ∈ ball 0 1, ∀ r j, 0 < j → j ≤ r →
      ‖iteratedFDeriv ℝ j (c i) x‖ ≤ L r)
    (hB : ∀ i, ∀ x ∈ ball 0 1, ∀ r j, 0 < j → j ≤ r →
      ‖iteratedFDeriv ℝ j (b i) (v (σ i).val (c i x))‖ ≤ L r)
    (hhol : ∀ i : d, ∀ x ∈ ball 0 1, ∀ y ∈ ball 0 1,
      ‖v i.val y - v i.val x‖ ≤ H * ‖y - x‖ ^ θ)
    (he : ∀ i : d, EqOn (v i.val) (b i ∘ v (σ i).val ∘ c i) (ball 0 1)) :
    ∃ C : ℕ → ℝ, DensePlaques v d (ball 0 1) C := by
  have hs := smooth_of_periodic_centers (σ := σ) (v := fun i : d ↦ v i.val)
    (b := b) (c := c) (q := q) hp hg hq hq1 hfix hc hfirst hb he
  have S : ContractingFamily σ (fun i ↦ v i.val) b c M q θ H L :=
    ⟨hq, hq1, hθ, hθ1, hH, hs, hc, hb, hfix, hfirst, hb1, hC, hB, hhol, he⟩
  exact dense_of_periodic_equation hd hcont S hp

/-- At every center, including nonperiodic centers, a single local
coordinate change straightens both the image and the zero fiber.
This statement only asserts a germ of the inverse chart. -/
theorem DensePlaques.retraction_chart {R : X → E → E} {C : ℕ → ℝ}
    (P : DensePlaques R d (ball 0 1) C) (hfix : ∀ x ∈ d, R x 0 = 0)
    (hid : ∀ x ∈ d, ∀ z ∈ ball 0 1, R x (R x z) = R x z) (x : X) :
    ∃ e : OpenPartialHomeomorph E E, 0 ∈ e.source ∧
      (e : E → E) = retractChart (R x) (fderiv ℝ (R x) 0) ∧
      e 0 = 0 ∧ ContDiffAt ℝ ∞ e 0 ∧ ContDiffAt ℝ ∞ e.symm 0 ∧
      ∀ᶠ z in 𝓝 (0 : E), e (R x z) = fderiv ℝ (R x) 0 (e z) ∧
        (R x z = z ↔ fderiv ℝ (R x) 0 (e z) = e z) ∧
        (R x z = 0 ↔ fderiv ℝ (R x) 0 (e z) = 0) := by
  have hz : (0 : E) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have h0 := ((P.tangent_projections hz hfix hid).2 x).1
  have hs := (P.smooth_with_bounds x 0 hz).1
  have hD := (hs.differentiableAt (by simp)).hasFDerivAt
  have hnear : ball (0 : E) 1 ∈ 𝓝 (R x 0) := by
    rw [h0]
    exact ball_mem_nhds _ zero_lt_one
  have hm : ∀ᶠ z in 𝓝 (0 : E), R x z ∈ ball 0 1 :=
    hD.continuousAt.preimage_mem_nhds hnear
  refine exists_retraction_chart (n := ∞) (by simp) hs h0 hD ?_
  filter_upwards [ball_mem_nhds (0 : E) zero_lt_one, hm] with z h₁ h₂
  exact P.idempotent hid x h₁ h₂

end SmoothDynamics.RankOne
