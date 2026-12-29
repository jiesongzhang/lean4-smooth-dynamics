import TheoremBBridge.ApproxDensity

/-!
# A uniform obstruction for arbitrary metric targets

A direct two-center argument applies without a countability assumption on
the target. If the fraction of failures stays small on every sufficiently
small ball, one can find a common comparison point for any two nearby
centers with the same bound and scale. Each such block has a locally
Lipschitz restriction. Positive outer mass of one block would contradict
the dimension gain.
-/

open Metric Set MeasureTheory Filter Real
open scoped Topology ENNReal NNReal
open SmoothDynamics.GraphDimension

namespace LedrappierYoung.Oscillation
noncomputable section

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [MetricSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {D L U ρ : ℝ} {f : X → Y}

private theorem two_centers (hvol : Regular μ D L U ρ) {x y : X} {C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε) (he : 2 * ε * U * 2 ^ D ≤ L)
    (hxy : 2 * dist x y ≤ ρ)
    (hx : badDensity μ f x C (2 * dist x y) < ε)
    (hy : badDensity μ f y C (2 * dist x y) < ε) :
    dist (f x) (f y) ≤ 3 * C * dist x y := by
  by_cases heq : x = y
  · simp [heq]
  let s := dist x y
  have hs : 0 < s := dist_pos.mpr heq
  have hR := mul_pos zero_lt_two hs
  let A := fun z => closedBall z (2*s) ∩ {w | C * dist z w < dist (f z) (f w)}
  have hbad (z : X) (hz : badDensity μ f z C (2*s) < ε) :
      μ.real (A z) < ε * (U * (2*s)^D) := by
    obtain ⟨hl,hu⟩ := hvol.bounds z _ hR hxy
    have hp := (mul_pos hvol.lower (rpow_pos_of_pos hR D)).trans_le hl
    exact ((div_lt_iff₀ hp).mp hz).trans_le (mul_le_mul_of_nonneg_left hu hε.le)
  have hm : μ.real (A x ∪ A y) < μ.real (closedBall x s) := by
    refine (measureReal_union_le _ _).trans_lt ((add_lt_add (hbad x hx) (hbad y hy)).trans_le ?_)
    refine le_trans ?_ (hvol.bounds x _ hs ((by linarith : s ≤ 2*s).trans hxy)).1
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hs.le]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right he (rpow_nonneg hs.le D))
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp (fun h => hm.not_ge (measureReal_mono h))
  have h₁ : dist x z ≤ s := mem_closedBall'.mp hz
  have h₂ : dist y z ≤ 2*s :=
    (dist_triangle_left y z x).trans (by
      change s + dist x z ≤ 2*s; linarith)
  have hu : dist (f x) (f z) ≤ C * dist x z := le_of_not_gt fun h =>
    hz' (.inl ⟨mem_closedBall'.mpr (h₁.trans (by linarith)),h⟩)
  have hv : dist (f y) (f z) ≤ C * dist y z := le_of_not_gt fun h =>
    hz' (.inr ⟨mem_closedBall'.mpr h₂,h⟩)
  refine (dist_triangle_right _ _ (f z)).trans ?_
  apply (add_le_add (hu.trans (mul_le_mul_of_nonneg_left h₁ hC))
    (hv.trans (mul_le_mul_of_nonneg_left h₂ hC))).trans_eq
  change _ = 3 * C * s
  ring

variable [SecondCountableTopology X] [MeasurableSpace Y] [BorelSpace Y]

/-- A single positive threshold for the upper density works at almost
every center and for every finite constant, even for a nonseparable target. -/
theorem Regular.ae_frequent_badDensity (hvol : Regular μ D L U ρ)
    (hf : AEMeasurable f μ) (hgain : dimH (univ : Set X) < lowerHD (μ.map f)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᵐ x ∂μ, ∀ C : ℝ, ∃ᶠ r : ℝ in 𝓝[>] 0,
      ε ≤ badDensity μ f x C r := by
  let ε := L / (2 * U * 2 ^ D)
  have hL := hvol.lower
  have hU := hvol.upper
  have hε : 0 < ε := by unfold ε; positivity
  have he : 2 * ε * U * 2 ^ D ≤ L := by
    apply le_of_eq
    unfold ε
    field_simp
  let δ := fun m : ℕ => 1 / ((m:ℝ)+1)
  let P := fun n m : ℕ => {x : X | ∀ r : ℝ, 0 < r → r < δ m → badDensity μ f x n r < ε}
  have hzero (n m : ℕ) : μ (P n m) = 0 := by
    have hloc : ∀ x ∈ P n m, PointwiseHolderWithin 1 f (P n m) x := by
      intro x hx
      refine ⟨3 * n,?_⟩
      have hδ : 0 < δ m := by unfold δ; positivity
      have hR := half_pos (lt_min hvol.radius hδ)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hR)] with y hy hy'
      rw [NNReal.coe_one, Real.rpow_one]
      by_cases heq : y = x
      · simp [heq]
      have hr := mul_pos zero_lt_two (dist_pos.mpr heq)
      have hs : 2 * dist y x < min ρ (δ m) := by linarith only [mem_ball.mp hy']
      obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs
      exact two_centers hvol (Nat.cast_nonneg n) hε he hs₁.le (hy _ hr hs₂) (hx _ hr hs₂)
    by_contra hne
    apply hgain.not_ge
    refine (lowerHD_map_le_dimH_image hf (pos_iff_ne_zero.mpr hne)).trans
      ((dimH_image_le_of_pointwise zero_lt_one hloc).trans ?_)
    simpa using dimH_mono (subset_univ (P n m))
  have hall : ∀ᵐ x ∂μ, ∀ n m, x ∉ P n m := by
    exact ae_all_iff.mpr fun n => ae_all_iff.mpr fun m =>
      ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using hzero n m)
  refine ⟨ε,hε,?_⟩
  filter_upwards [hall] with x hx C
  intro h
  obtain ⟨n,hn⟩ := exists_nat_ge C
  obtain ⟨R,hR,hR'⟩ := Metric.mem_nhdsWithin_iff.mp h
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hR
  apply hx n m
  intro r hr hr'
  have hmem : r ∈ ball (0:ℝ) R := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr]
    exact hr'.trans hm
  refine lt_of_le_of_lt ?_ (not_le.mp (hR' ⟨hmem,hr⟩))
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  exact measureReal_mono (inter_subset_inter_right _ fun y hy =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hn dist_nonneg) hy)

end
end LedrappierYoung.Oscillation
