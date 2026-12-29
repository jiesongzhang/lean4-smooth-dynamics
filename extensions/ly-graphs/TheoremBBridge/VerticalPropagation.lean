import TheoremBBridge.VerticalDirectional
import RenormalisationCLT.Manifold.ChartMetric

/-!
# Nonuniform contraction of a whole disk

The finite-time product estimate applies whenever all earlier iterates
remain close. On a sufficiently small parameter ball it gives the next
bound uniformly by integrating the differential along radial segments.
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

open Metric

variable {M : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] {T : M ≃ M}
    {C U : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
variable {g : ℝ × ℝ → M} {c K δ : ℝ} {k : ℕ}

omit [RiemannianBundle TX(3,M)] in
theorem eventually_smooth (hg : ContMDiffAt A I(3) 1 g 0) :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ContMDiffAt A I(3) 1 g p := by
  let e := chartAt E(3) (g 0)
  have hh : ContDiffAt ℝ 1 (⇑e ∘ g) 0 := by
    have hu := (contMDiffAt_iff.mp hg).2
    rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at hu
    exact hu
  have hu : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), g p ∈ e.source :=
    hg.continuousAt (chart_source_mem_nhds _ _)
  filter_upwards [hh.eventually (by simp), hu.eventually_nhds] with p hp hp'
  have ht : ContMDiffAt I(3) I(3) 1 e.symm (e (g p)) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hp'.self_of_nhds))
  apply (ht.comp (f := ⇑e ∘ g) p (contMDiffAt_iff_contDiffAt.mpr hp)).congr_of_eventuallyEq
  filter_upwards [hp'] with q hq using (e.left_inv hq).symm

variable [IsRiemannianManifold I(3) M]

set_option maxHeartbeats 1400000 in
theorem contract (hC : InvariantTangentLine 3 T C) (hU : InvariantTangentLine 3 T U)
    (hf : ContMDiff I(3) I(3) 1 T) (hi : ContMDiff I(3) I(3) 1 T.symm)
    (hdom : ∀ x, lineExpansion 3 T C x ≤ lineExpansion 3 T U x)
    (hg : ContMDiffAt A I(3) 1 g 0) (hK : 0 ≤ K)
    (h : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), AdaptedAt g C U K p)
    (hc : 0 < c) (hδ : 0 < δ)
    (hprod : ∀ (y : M) (n : ℕ), (∀ j < n,
      dist (T.symm^[j] (g 0)) (T.symm^[j] y) ≤ δ) →
      1 ≤ (k : ℝ) * Real.exp (-(c/4) * n) * pastProduct T (lineExpansion 3 T C) n y) :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), g p ∈ Tube T (c/4) δ (g 0) := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp ((eventually_smooth hg).and h)
  let B := 3 * (k : ℝ) * K
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨u,hu,hle⟩ := exists_between (lt_min hr (show 0 < δ/(B+1) by positivity))
  have hbu : B * u ≤ δ := by
    have hi := (lt_div_iff₀ (by positivity : 0 < B+1)).mp (lt_min_iff.mp hle).2
    nlinarith
  have hS (p : ℝ × ℝ) (hp : p ∈ ball (0:ℝ × ℝ) u) :
      ContMDiffAt A I(3) 1 g p ∧ AdaptedAt g C U K p :=
    hsub (ball_subset_ball (lt_min_iff.mp hle).1.le hp)
  suffices hl : ∀ n : ℕ, ∀ p ∈ ball (0:ℝ × ℝ) u,
      dist (T.symm^[n] (g 0)) (T.symm^[n] (g p)) ≤ δ * Real.exp (-(c/4) * n) by
    filter_upwards [ball_mem_nhds _ hu] with p hp n using hl n _ hp
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp
    have hb (q : ℝ × ℝ) (hq : q ∈ ball (0:ℝ × ℝ) u) :
        ‖derivative (T.symm^[n] ∘ g) q‖ ≤ B * Real.exp (-(c/4) * n) := by
      have hh := hprod (g q) n (fun j hj => (ih j hj q hq).trans
        (mul_le_of_le_one_right hδ.le (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg j)))))
      exact (iterate_bound hC hU hf hi hdom (hS q hq).1 (hS q hq).2 n
        (by positivity : 0 ≤ (k : ℝ) * Real.exp (-(c/4) * n)) hh).trans_eq (by unfold B; ring)
    have hdist := RenormalisationCLT.Manifold.dist_manifold_le_of_norm_mfderiv_ball
      (I := I(3)) (f := T.symm^[n] ∘ g) (show 0 ≤ B * Real.exp (-(c/4) * n) by positivity)
      (mem_ball_self hu) hp (fun q hq =>
        (((hi.iterate n) _).comp q (hS q hq).1).contMDiffWithinAt) hb
    apply hdist.trans
    rw [mul_right_comm, dist_comm (0 : ℝ × ℝ)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (mem_ball.mp hp).le hB).trans hbu) (Real.exp_pos _).le

end DiskContraction
end
end LedrappierYoung.Vertical
