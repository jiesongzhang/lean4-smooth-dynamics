import TheoremBBridge.FamilyHolder

/-!
# The largest Hölder exponent of a Fourier graph at each point

An arbitrary larger power estimate fails even when the witness is
restricted to a small interval of the expanding orbit. The same point
witnesses failure for the scalar value and the projective graph.
At and below the critical exponent the bound holds on the whole torus.
-/

open Set Real Filter Topology InvariantGraphs.ExampleCat
open LedrappierYoung.CatModel
open scoped NNReal

namespace LedrappierYoung.Fourier

noncomputable section

variable {c : ℝ}

/-- Both violations can be witnessed on the same short expanding arc. -/
theorem holder_violation (d : Data) (i : Bool) (hc : 1 < c) (hl : c < d.l) (x : X)
    {β : ℝ} (hβ : ratio d c < β) (C : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, |t| < r ∧ dist (orbit d.v t x) x < r ∧
      C * dist (orbit d.v t x) x ^ β < |value d c (orbit d.v t x) - value d c x| ∧
      C * dist (orbit d.v t x) x ^ β < dist (lift d i c (orbit d.v t x)) (lift d i c x) := by
  obtain ⟨K,hK,hlo⟩ := scalarWitness d hc hl
  obtain ⟨B,hB,hg⟩ := patch d i hc
  obtain ⟨L,hL,hv⟩ := orbit_bound d.v
  let M := max 0 C
  have hM : 0 ≤ M := le_max_left _ _
  have hB' := zero_lt_one.trans_le hB
  have hbig := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hβ)).eventually
    (eventually_gt_atTop (B * M * L^β / K))
  obtain ⟨ρ,hρ,hρ'⟩ := ((show ∀ᶠ z : ℝ in 𝓝[>] 0, z ∈ Ioo 0 (min (min r 1) (r/L))
      from Ioo_mem_nhdsGT (lt_min (lt_min hr one_pos) (div_pos hr hL))).and hbig).exists
  obtain ⟨hr₁,hr₂⟩ := lt_min_iff.mp hρ.2
  obtain ⟨hr',h₁⟩ := lt_min_iff.mp hr₁
  have hpos : B * M * L^β * ρ^β < K * ρ ^ ratio d c := by
    rw [Real.rpow_sub hρ.1,div_lt_div_iff₀ hK (rpow_pos_of_pos hρ.1 β)] at hρ'
    rwa [mul_comm K]
  obtain ⟨t,ht,hlo'⟩ := hlo x ρ hρ.1 h₁.le
  have hd := (hv t x).trans_lt (mul_lt_mul_of_pos_left ht hL)
  have ht' : dist (orbit d.v t x) x < r :=
    hd.trans ((lt_div_iff₀' hL).mp hr₂)
  refine ⟨t,ht.trans hr',ht',?_⟩
  have he : 0 < β := (ratio_mem d hc hl).1.trans hβ
  have hb : B * M * dist (orbit d.v t x) x ^ β <
      |value d c (orbit d.v t x) - value d c x| := by
    refine lt_of_le_of_lt ?_ (hpos.trans_le hlo')
    rw [mul_assoc (B*M),← Real.mul_rpow hL.le hρ.1.le]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow dist_nonneg hd.le he.le) (by positivity)
  have hCM : C ≤ M := le_max_right _ _
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (hCM.trans (le_mul_of_one_le_left hM hB)) (by positivity)) hb,?_⟩
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hCM (by positivity)) ?_
  apply lt_of_mul_lt_mul_left _ hB'.le
  rw [← mul_assoc]
  exact hb.trans_le (hg _ _).1

theorem value_holder_of_le (d : Data) (hc : 1 < c) (hl : c < d.l) {β : ℝ≥0}
    (hβ : (β : ℝ) ≤ ratio d c) :
    ∃ C : ℝ≥0, HolderWith C β (value d c) := by
  obtain ⟨K,hK,h⟩ := value_holder d hc hl
  let C : ℝ≥0 := ⟨K,hK.le⟩
  refine ⟨C,fun x y => ?_⟩
  have hd : dist (value d c x) (value d c y) ≤ (C : ℝ) * dist x y ^ (β : ℝ) := by
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with he | hxy
    · obtain rfl := dist_eq_zero.mp he.symm
      rw [dist_self]
      positivity
    rw [Real.dist_eq]
    exact (h x y).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge hxy (diameter_bound x y) hβ) hK.le)
  have he := ENNReal.ofReal_le_ofReal hd
  rwa [← edist_dist,ENNReal.ofReal_mul C.coe_nonneg,ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg β.coe_nonneg,← edist_dist] at he

theorem value_pointwise_holder_iff (d : Data) (hc : 1 < c) (hl : c < d.l)
    (x : X) (β : ℝ≥0) :
    (∃ C : ℝ, ∀ᶠ y in 𝓝 x,
      |value d c y - value d c x| ≤ C * dist y x ^ (β : ℝ)) ↔
        (β : ℝ) ≤ ratio d c := by
  constructor
  · rintro ⟨C,hC⟩
    by_contra! hβ
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hC
    obtain ⟨t,_,ht,hbad,_⟩ := holder_violation d false hc hl x hβ C hr
    exact hbad.not_ge (hs (Metric.mem_ball.mpr ht))
  intro hβ
  obtain ⟨C,hC⟩ := value_holder_of_le d hc hl hβ
  exact ⟨C,Eventually.of_forall fun y => (Real.dist_eq _ _).symm.trans_le (hC.dist_le y x)⟩

theorem value_holder_iff (d : Data) (hc : 1 < c) (hl : c < d.l) (β : ℝ≥0) :
    (∃ C : ℝ≥0, HolderWith C β (value d c)) ↔ (β : ℝ) ≤ ratio d c := by
  refine ⟨?_,value_holder_of_le d hc hl⟩
  rintro ⟨C,hC⟩
  exact (value_pointwise_holder_iff d hc hl 0 β).mp
    ⟨C,Eventually.of_forall fun y => (Real.dist_eq _ _).symm.trans_le (hC.dist_le y 0)⟩

theorem lift_pointwise_holder_iff (d : Data) (i : Bool) (hc : 1 < c) (hl : c < d.l)
    (x : X) (β : ℝ≥0) :
    (∃ C : ℝ, ∀ᶠ y in 𝓝 x,
      dist (lift d i c y) (lift d i c x) ≤ C * dist y x ^ (β : ℝ)) ↔
        (β : ℝ) ≤ ratio d c := by
  constructor
  · rintro ⟨C,hC⟩
    by_contra! hβ
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hC
    obtain ⟨t,_,ht,_,hbad⟩ := holder_violation d i hc hl x hβ C hr
    exact hbad.not_ge (hs (Metric.mem_ball.mpr ht))
  intro hβ
  obtain ⟨C,hC⟩ := lift_holder_of_le d i hc hl hβ
  exact ⟨C,Eventually.of_forall fun y => hC.dist_le y x⟩

theorem lift_holder_iff (d : Data) (i : Bool) (hc : 1 < c) (hl : c < d.l) (β : ℝ≥0) :
    (∃ C : ℝ≥0, HolderWith C β (lift d i c)) ↔ (β : ℝ) ≤ ratio d c := by
  refine ⟨?_,lift_holder_of_le d i hc hl⟩
  rintro ⟨C,hC⟩
  exact (lift_pointwise_holder_iff d i hc hl 0 β).mp
    ⟨C,Eventually.of_forall fun y => hC.dist_le y 0⟩

end
end LedrappierYoung.Fourier
