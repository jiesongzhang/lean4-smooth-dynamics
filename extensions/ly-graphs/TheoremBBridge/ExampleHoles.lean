import TheoremBBridge.ExampleDrop
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# A fixed fraction of mass lost at each eligible scale

Only the two oscillation inequalities and uniform volume bounds on
small balls enter the argument. The graph-ball preimage can be
disconnected, and no measurability of a choice of holes is required.
-/

open Set Filter Metric Topology Real MeasureTheory
open scoped ENNReal NNReal


namespace LedrappierYoung.Oscillation
noncomputable section

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  {g : X → Y} {θ K C δ R r : ℝ}

theorem select_scale (hθ : 0 < θ) (hK : 0 < K) (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ 3 * C * δ ^ θ ≤ K/4 := by
  have ht : Tendsto (fun δ : ℝ => 3 * C * δ ^ θ) (𝓝[>] 0) (𝓝 0) := by
    have hh := (Real.continuousAt_rpow_const (0:ℝ) θ (.inr hθ.le)).continuousWithinAt
      (s := Ioi (0:ℝ))
    simpa [Real.zero_rpow hθ.ne'] using hh.tendsto.const_mul (3*C)
  obtain ⟨δ,hδ,hs,hk⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
      (show (0:ℝ) < 1/4 by norm_num))).and (ht.eventually (ge_mem_nhds
        (by positivity : 0 < K/4))))).exists
  exact ⟨δ,hδ,hs,hk⟩

private theorem two_near (hθ : 0 < θ) (hC : 0 ≤ C)
    (hu : ∀ x y, dist (g x) (g y) ≤ C * dist x y ^ θ)
    {z : Y} {x y : X}
    (hx : x ∈ thickening R (g ⁻¹' closedBall z r))
    (hy : y ∈ thickening R (g ⁻¹' closedBall z r)) :
    dist (g y) (g x) ≤ 2*r + 2*C * R^θ := by
  have near (q : X) (hq : q ∈ thickening R (g ⁻¹' closedBall z r)) :
      dist (g q) z ≤ C * R^θ + r := by
    obtain ⟨p,hp,hpq⟩ := mem_thickening_iff.mp hq
    exact (dist_triangle _ (g p) _).trans (add_le_add ((hu _ _).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow dist_nonneg hpq.le hθ.le) hC))
      (mem_closedBall.mp hp))
  refine (dist_triangle_right _ _ z).trans ?_
  linarith [near _ hx, near _ hy]

theorem restricted_hole (hθ : 0 < θ) (hK : 0 < K) (hC : 0 ≤ C)
    (hu : ∀ x y, dist (g x) (g y) ≤ C * dist x y ^ θ)
    (hδ : 0 < δ) (hs : δ < 1/4) (hk : 3*C*δ^θ ≤ K/4)
    (hR : 0 < R) (hr : r ≤ K/8 * R^θ)
    {x : X} (ho : ∃ y, dist y x ≤ R/2 ∧ K * R ^ θ ≤ dist (g y) (g x))
    {z : Y} {S : Set X} (hS : S ⊆ g ⁻¹' closedBall z r) (hx : x ∈ thickening (δ*R) S) :
    ∃ y, closedBall y (δ*R) ⊆ closedBall x R ∩
      (thickening R S \ thickening (δ*R) S) := by
  obtain ⟨y,hy,hg⟩ := ho
  have hscale := mul_lt_mul_of_pos_right hs hR
  refine ⟨y,fun w hw => ?_⟩
  have hd : dist w y ≤ δ * R := hw
  have hd' := (dist_triangle w y x).trans (add_le_add hd hy)
  refine ⟨mem_closedBall.mpr (by linarith),?_,?_⟩
  · obtain ⟨p,hp,hxp⟩ := mem_thickening_iff.mp hx
    exact mem_thickening_iff.mpr ⟨p,hp,by linarith [dist_triangle w x p]⟩
  intro he
  have hb := two_near hθ hC hu (thickening_subset_of_subset _ hS hx)
    (thickening_subset_of_subset _ hS he)
  have hc := (hu w y).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow dist_nonneg hd hθ.le) hC)
  rw [Real.mul_rpow hδ.le hR.le] at hb hc
  have hi := mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hR.le θ)
  rw [dist_comm] at hc
  linarith [dist_triangle (g y) (g w) (g x),mul_pos hK (rpow_pos_of_pos hR θ)]

theorem hole (hθ : 0 < θ) (hK : 0 < K) (hC : 0 ≤ C)
    (hu : ∀ x y, dist (g x) (g y) ≤ C * dist x y ^ θ)
    (hδ : 0 < δ) (hs : δ < 1/4) (hk : 3*C*δ^θ ≤ K/4)
    (hR : 0 < R) (hr : r ≤ K/8 * R^θ)
    {x : X} (ho : ∃ y, dist y x ≤ R/2 ∧ K * R ^ θ ≤ dist (g y) (g x))
    {z : Y} (hx : x ∈ thickening (δ*R) (g ⁻¹' closedBall z r)) :
    ∃ y, closedBall y (δ*R) ⊆ closedBall x R ∩
      (thickening R (g ⁻¹' closedBall z r) \ thickening (δ*R) (g ⁻¹' closedBall z r)) :=
  restricted_hole hθ hK hC hu hδ hs hk hR hr ho (z := z) (Subset.refl _) hx

end
end LedrappierYoung.Oscillation
