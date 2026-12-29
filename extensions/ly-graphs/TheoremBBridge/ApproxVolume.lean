import TheoremBBridge.ApproxDensity
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Lower ball masses for arbitrary measures on a regular base

The reference measure only supplies a lower bound for the volume of
small balls. At scale r, integrate over pairs at distance at most r/2
in both orders. If a center carries too little mass in its r-ball, the
r/2-ball at each neighbor has at most that mass. The resulting estimates
are summable on dyadic scales. Absolute continuity is unnecessary.
-/

open Set Metric Filter MeasureTheory Real
open scoped ENNReal Topology

namespace LedrappierYoung.Oscillation
noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {D L U ρ : ℝ}

private theorem sparse_centers {r l u : ℝ} (hl : 0 < l) (hu : 0 ≤ u)
    (h : ∀ x, l ≤ ν.real (closedBall x (r/2))) :
    μ {x | μ.real (closedBall x r) < l*u} ≤ ENNReal.ofReal (u * ν.real univ) := by
  let A := {x | μ.real (closedBall x r) < l*u}
  let S : Set (X × X) := {z | dist z.1 z.2 ≤ r/2}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_fst.dist measurable_snd) measurable_const
  let π₀ := (μ.restrict A).prod ν
  have h₁ : ENNReal.ofReal l * μ A ≤ π₀ S := by
    rw [Measure.prod_apply hS,← Measure.restrict_apply_univ (μ := μ) (s := A),
      ← lintegral_const]
    refine lintegral_mono fun x => ?_
    have he : Prod.mk x ⁻¹' S = closedBall x (r/2) := by
      ext y
      simp only [S,mem_preimage,mem_ofPred_eq,mem_closedBall,dist_comm x y]
    rw [he,← ofReal_measureReal (measure_ne_top ν _)]
    exact ENNReal.ofReal_le_ofReal (h x)
  have h₂ : π₀ S ≤ ENNReal.ofReal (l*u) * ν univ := by
    rw [Measure.prod_apply_symm hS,← lintegral_const]
    refine lintegral_mono fun y => ?_
    change (μ.restrict A) (closedBall y (r/2)) ≤ _
    rw [Measure.restrict_apply measurableSet_closedBall]
    rcases (closedBall y (r/2) ∩ A).eq_empty_or_nonempty with he|⟨x,hx,hx'⟩
    · rw [he,measure_empty]; exact zero_le
    have hsub : closedBall y (r/2) ∩ A ⊆ closedBall x r := by
      intro z hz
      exact mem_closedBall.mpr ((dist_triangle_right z x y).trans (by
        linarith only [mem_closedBall.mp hx,mem_closedBall.mp hz.1]))
    refine (measure_mono hsub).trans ?_
    rw [← ofReal_measureReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hx')
  have hh := ENNReal.toReal_mono (by finiteness) (h₁.trans h₂)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hl.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg hl.le hu),mul_assoc] at hh
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ A) (by positivity)).mpr
    (le_of_mul_le_mul_left hh hl)

private theorem lower_dyadic (μ : Measure X) [IsFiniteMeasure μ]
    (hvol : Regular ν D L U ρ) {q : ℝ} (hq : D < q) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      (L * (1/2 : ℝ) ^ D) * ((1/2 : ℝ)^n) ^ q ≤ μ.real (closedBall x ((1/2 : ℝ)^n)) := by
  let r := fun n : ℕ => (1/2 : ℝ)^n
  let A := fun n : ℕ => {x | r n ≤ ρ ∧
    μ.real (closedBall x (r n)) < (L * (1/2 : ℝ) ^ D) * (r n) ^ q}
  have half : (0 : ℝ) < 1/2 := by norm_num
  have half' : (1/2 : ℝ) < 1 := by norm_num
  have hr (n) : 0 < r n := pow_pos half _
  have hbad (n : ℕ) :
      μ (A n) ≤ ENNReal.ofReal ((((1/2:ℝ) ^ (q-D)) ^ n) * ν.real univ) := by
    by_cases hρ : r n ≤ ρ
    · have he : (L * (1/2 : ℝ) ^ D) * (r n) ^ q =
          (L * (r n / 2)^D) * ((1/2:ℝ) ^ (q-D)) ^ n := by
        rw [← Real.rpow_mul_natCast half.le,mul_comm (q-D),Real.rpow_natCast_mul half.le,
          show r n / 2 = (1/2) * r n by ring,Real.mul_rpow half.le (hr n).le]
        change _ = L * (_ * (r n)^D) * (r n)^(q-D)
        rw [mul_assoc L _ ((r n)^(q-D)),mul_assoc _ ((r n)^D),← Real.rpow_add (hr n),add_sub_cancel]
        ring
      refine le_trans (measure_mono ?_) (sparse_centers (μ := μ) (ν := ν) (r := r n)
        (mul_pos hvol.lower (rpow_pos_of_pos (half_pos (hr n)) D))
        (by positivity : 0 ≤ ((1/2:ℝ) ^ (q-D)) ^ n) ?_)
      · intro x hx
        exact lt_of_lt_of_eq hx.2 he
      intro x
      exact (hvol.bounds x _ (half_pos (hr n)) ((half_le_self (hr n).le).trans hρ)).1
    · have he : A n = ∅ := eq_empty_of_forall_notMem fun _ hx => hρ hx.1
      rw [he,measure_empty]; exact zero_le
  have hsum := (summable_geometric_of_lt_one
    (rpow_nonneg half.le (q-D)) (rpow_lt_one half.le half' (sub_pos.mpr hq))).mul_right
      (ν.real univ)
  have hfin : (∑' n, μ (A n)) ≠ ∞ :=
    ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (tsum_le_tsum hbad)
  filter_upwards [ae_eventually_notMem hfin] with x hx
  filter_upwards [hx,(tendsto_pow_atTop_nhds_zero_of_lt_one half.le half').eventually
    (ge_mem_nhds hvol.radius)] with n hn hn'
  exact le_of_not_gt fun h => hn ⟨hn',h⟩

/-- Every finite measure on the same space, including a singular one,
has upper local dimension at most the reference dimension almost everywhere. -/
theorem Regular.ae_lowerMass (hvol : Regular ν D L U ρ) (hD : 0 ≤ D)
    (μ : Measure X) [IsFiniteMeasure μ] : ∀ᵐ x ∂μ, LowerMass μ D x := by
  have h := ae_all_iff.mpr fun q : ℚ =>
    ae_all_iff.mpr fun hq : D < (q : ℝ) => lower_dyadic μ hvol hq
  filter_upwards [h] with x hx s hs
  obtain ⟨q,hq,hqs⟩ := exists_rat_btwn hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx q hq)
  have half : (0 : ℝ) < 1/2 := by norm_num
  have half' : (1/2 : ℝ) < 1 := by norm_num
  have hL := hvol.lower
  refine ⟨(L * (1/2:ℝ)^D) * (1/2:ℝ)^(q:ℝ),by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min (pow_pos half N) one_pos)] with r hr
  obtain ⟨hrN,hr₁⟩ := lt_min_iff.mp hr.2
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one hr.1 hr₁.le half half'
  have hNn : N ≤ n+1 := by
    by_contra! hlt
    exact not_lt_of_ge (pow_le_pow_of_le_one half.le half'.le hlt.le) (hn.trans hrN)
  refine le_trans ?_ ((hN _ hNn).trans (measureReal_mono (closedBall_subset_closedBall hn.le)))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge hr.1 hr₁.le hqs.le) (rpow_nonneg half.le _)) ?_
  rw [← Real.mul_rpow half.le hr.1.le,pow_succ']
  exact rpow_le_rpow (mul_nonneg half.le hr.1.le) (mul_le_mul_of_nonneg_left hn' half.le) (hD.trans hq.le)

end
end LedrappierYoung.Oscillation
