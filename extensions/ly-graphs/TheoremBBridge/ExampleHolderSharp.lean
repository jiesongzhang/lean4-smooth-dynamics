import TheoremBBridge.ExampleHolder

/-!
# Pointwise sharpness and an explicit sequence at the origin

At each center every larger power bound fails, already on the expanding
line. At the origin the sequence with unstable parameter `lam⁻¹ ^ n`
gives an explicit lower bound on height and on ambient distance.
-/

open Real Set Filter Topology
open scoped NNReal
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane} {g : X → X × Plane}

/-- A larger exponent fails at every center, with arbitrary prefactor and
inside every neighborhood. The witnesses stay on the expanding line. -/
theorem holder_violation (h : GraphProperties F g a b c) (hc : 1 < c) (hl : c < lam)
    (x : X) {β : ℝ} (hβ : exponent c < β) (C : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ u : ℝ, |u| < r ∧ dist (E u x) x < r ∧
      C * dist (E u x) x ^ β < dist (g (E u x)) (g x) := by
  obtain ⟨K,_,hK,_,hb⟩ := ambient_bounds h
  let M := max 0 C
  have hM : 0 ≤ M := le_max_left _ _
  have hbig := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hβ)).eventually
    (eventually_gt_atTop (M/K))
  obtain ⟨ρ,hρ,hρ'⟩ := ((show ∀ᶠ z : ℝ in 𝓝[>] 0, z ∈ Ioo 0 (min r 1) from
    Ioo_mem_nhdsGT (lt_min hr one_pos)).and hbig).exists
  have hpos : M * ρ ^ β < K * ρ ^ exponent c := by
    rw [Real.rpow_sub hρ.1,div_lt_div_iff₀ hK (rpow_pos_of_pos hρ.1 β)] at hρ'
    rwa [mul_comm K]
  obtain ⟨hr',h₁⟩ := lt_min_iff.mp hρ.2
  have hs := hpos.trans_le (hb x ρ hρ.1 h₁.le).1
  let _ : Nonempty {u : ℝ // |u| < ρ} := ⟨0,by simpa using hρ.1⟩
  unfold ambientOsc at hs
  obtain ⟨⟨u,hu⟩,hud⟩ := exists_lt_of_lt_ciSup hs
  have hd : dist (E u x) x < ρ := by
    rw [local_distance (hu.trans h₁).le]
    linarith [hρ.1]
  refine ⟨u,hu.trans hr',hd.trans hr',lt_of_le_of_lt ?_ hud⟩
  exact mul_le_mul (le_max_right _ _) (rpow_le_rpow dist_nonneg hd.le
    ((exponent_mem hc hl).1.trans hβ).le) (by positivity) hM

/-- The maximum pointwise Hölder exponent at each center is the same
ratio of logarithms. The estimate at the endpoint holds globally. -/
theorem pointwise_holder_iff (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (x : X) (β : ℝ≥0) :
    (∃ C : ℝ, ∀ᶠ y in 𝓝 x,
      dist (sectionMap i c y) (sectionMap i c x) ≤ C * dist y x ^ (β : ℝ)) ↔
        (β : ℝ) ≤ exponent c := by
  constructor
  · rintro ⟨C,hC⟩
    by_contra! hβ
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hC
    obtain ⟨u,_,hu,hbad⟩ := holder_violation h hc hl x hβ C hr
    exact hbad.not_ge (hs (Metric.mem_ball.mpr hu))
  intro hβ
  obtain ⟨C,hC⟩ := graph_holder_of_le h hc hl hβ
  exact ⟨C,Eventually.of_forall fun y => hC.dist_le y x⟩

theorem graph_holder_iff (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (β : ℝ≥0) :
    (∃ C : ℝ≥0, HolderWith C β (sectionMap i c)) ↔ (β : ℝ) ≤ exponent c := by
  refine ⟨?_,graph_holder_of_le h hc hl⟩
  rintro ⟨C,hC⟩
  exact (pointwise_holder_iff h hc hl 0 β).mp
    ⟨C,Eventually.of_forall fun y => hC.dist_le y 0⟩

/-- The sign at the origin gives a lower bound without absolute values.
The term with index `n` has phase `π` at this parameter. -/
theorem origin_height_lower (hc : 1 < c) (n : ℕ) :
    2 * c⁻¹ * c⁻¹ ^ n ≤ height c (E (lam⁻¹ ^ n) 0) - height c 0 := by
  have h := ScalarExample.graph_eq_u (c := c) T_E T_zero wave 0
  rw [E_zero] at h
  rw [height,ScalarExample.graph_eq_u T_E T_zero wave,h]
  exact ScalarExample.lower one_lt_lam hc n

/-- On the same explicit sequence the base distances are exactly half
the parameter, while the global ambient distances admit the lower bound. -/
theorem origin_graph_lower (h : GraphProperties F (sectionMap i c) a b c) (hc : 1 < c) :
    ∃ K > (0 : ℝ), ∀ n : ℕ, dist (E (lam⁻¹ ^ n) 0) 0 = lam⁻¹ ^ n / 2 ∧
      K * c⁻¹ ^ n ≤ dist (sectionMap i c (E (lam⁻¹ ^ n) 0)) (sectionMap i c 0) := by
  obtain ⟨B,hB,hg⟩ := chart_comparison h
  have hp := zero_lt_one.trans_le hB
  have hcp := zero_lt_one.trans hc
  have hv := zero_lt_one.trans one_lt_lam
  refine ⟨2 * c⁻¹ / B,by positivity,fun n => ⟨?_,?_⟩⟩
  · have ht : |lam⁻¹ ^ n| = lam⁻¹ ^ n := abs_of_pos (by positivity)
    have hu : |lam⁻¹ ^ n| ≤ 1 := by
      rw [ht]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ one_lt_lam.le)
    rw [local_distance hu,ht]
  rw [div_mul_eq_mul_div,div_le_iff₀' hp]
  refine (origin_height_lower hc n).trans ((le_abs_self _).trans (le_trans ?_ (hg _ _).1))
  rw [Prod.dist_eq]
  simp only [chartPoint,sectionMap,coords_embed,dist_axis]
  exact le_max_right _ _

end
end LedrappierYoung.CatModel
