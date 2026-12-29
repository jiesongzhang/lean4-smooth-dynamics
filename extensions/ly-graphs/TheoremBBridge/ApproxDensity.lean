import TheoremBBridge.ExampleLoss
import SmoothDynamicsErgodic.LowerDimension

/-!
# Approximate Hölder obstructions from a strict Hausdorff gain

The points satisfying a Hölder estimate lie in the preimage of a small
ball about the image of the center. Upper mass bounds for these balls
can be tested simultaneously at every exponent below lower Hausdorff
dimension. A lower mass estimate in the base then forces the proportion
of violations to tend to one.
-/

open Set Metric MeasureTheory Filter Real
open scoped Topology ENNReal
open SmoothDynamics.GraphDimension

namespace LedrappierYoung.Oscillation
noncomputable section

variable {X Y Z : Type*} [MetricSpace X] [MeasurableSpace X] [MetricSpace Y] [MetricSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {f : X → Y} {D L U ρ d β : ℝ}

/-- Relative mass of the failures of a Hölder estimate on a closed ball. -/
def badHolderDensity (μ : Measure X) (f : X → Y) (x : X) (β C r : ℝ) : ℝ :=
  μ.real (closedBall x r ∩ {y | C * dist x y ^ β < dist (f x) (f y)}) /
    μ.real (closedBall x r)

/-- Relative mass of the failures of a Lipschitz estimate on a closed ball. -/
def badDensity (μ : Measure X) (f : X → Y) (x : X) (C r : ℝ) : ℝ :=
  μ.real (closedBall x r ∩ {y | C * dist x y < dist (f x) (f y)}) /
    μ.real (closedBall x r)

/-- A pointwise lower mass estimate, with arbitrary slack in the exponent. -/
def LowerMass (μ : Measure X) (D : ℝ) (x : X) : Prop :=
  ∀ s : ℝ, D < s → ∃ L : ℝ, 0 < L ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0, L * r ^ s ≤ μ.real (closedBall x r)

omit [IsFiniteMeasure μ] in
theorem Regular.lowerMass (hvol : Regular μ D L U ρ) (x : X) : LowerMass μ D x := by
  intro s hs
  refine ⟨L,hvol.lower,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (lt_min hvol.radius one_pos)] with r hr
  exact (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge hr.1 (le_min_iff.mp hr.2).2 hs.le) hvol.lower.le).trans
      (hvol.bounds x r hr.1 (le_min_iff.mp hr.2).1).1

private theorem small_power {p : ℝ} (hp : 0 < p) (C : ℝ) :
    Tendsto (fun r : ℝ => C * r ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hh := (Real.continuousAt_rpow_const (0:ℝ) p (.inr hp.le)).continuousWithinAt
    (s := Ioi (0:ℝ))
  simpa [Real.zero_rpow hp.ne'] using hh.tendsto.const_mul C

private theorem density_of_power (x : X) {C K s p : ℝ}
    (hL : 0 < L) (hK : 0 < K) (hp : s < p)
    (hl : ∀ᶠ r : ℝ in 𝓝[>] 0, L * r ^ s ≤ μ.real (closedBall x r))
    (hu : ∀ᶠ r : ℝ in 𝓝[>] 0,
      μ.real (closedBall x r) ≤
        μ.real (closedBall x r ∩ {y | C * dist x y ^ β < dist (f x) (f y)}) + K * r ^ p) :
    Tendsto (badHolderDensity μ f x β C) (𝓝[>] 0) (𝓝 1) := by
  have ht := (small_power (sub_pos.mpr hp) (K/L))
  have hlim := tendsto_const_nhds (x := (1:ℝ)) |>.sub ht
  rw [sub_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [hl,hu,self_mem_nhdsWithin] with r hr hu' (hr₀ : 0 < r)
    have hpos := (mul_pos hL (rpow_pos_of_pos hr₀ s)).trans_le hr
    unfold badHolderDensity
    rw [le_div_iff₀ hpos,sub_mul,one_mul,sub_le_iff_le_add]
    refine hu'.trans (add_le_add le_rfl ?_)
    rw [Real.rpow_sub hr₀,div_mul_div_comm]
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  · filter_upwards [hl,self_mem_nhdsWithin] with r hr (hr₀ : 0 < r)
    exact (div_le_one ((mul_pos hL (rpow_pos_of_pos hr₀ s)).trans_le hr)).mpr
      (measureReal_mono inter_subset_left)

variable [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] {g : X → Z}

omit [MetricSpace X] in
private theorem image_powers (hg : AEMeasurable g μ)
    (hgain : ENNReal.ofReal d ≤ lowerHD (μ.map g)) :
    ∀ᵐ x ∂μ, ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < d →
      ∀ᶠ R : ℝ in 𝓝[>] 0, μ.real (g ⁻¹' ball (g x) R) ≤ R ^ (q : ℝ) := by
  refine ae_all_iff.mpr fun q => ae_all_iff.mpr fun hq => ae_all_iff.mpr fun hqd => ?_
  have h := ((ENNReal.ofReal_lt_ofReal_iff (hq.trans hqd)).mpr hqd).trans_le hgain
  filter_upwards [ae_of_ae_map hg
      (SmoothDynamicsErgodic.ae_ball_bound_of_lt_lowerHD hq.le h)] with x hx
  filter_upwards [hx] with R hR
  rw [measureReal_def, Measure.map_apply_of_aemeasurable hg measurableSet_ball] at hR
  exact hR

/-- This applies both to the observation itself and to its graph.
Both the exponent and the constant can be chosen after the center. -/
theorem ae_badHolderDensity_of_bound {B : ℝ} (hD : 0 ≤ D) (hd : D < d)
    (hbase : ∀ᵐ x ∂μ, LowerMass μ D x)
    (hg : AEMeasurable g μ) (hgain : ENNReal.ofReal d ≤ lowerHD (μ.map g))
    (hB : 0 < B) (hctrl : ∀ x y, dist (g x) (g y) ≤ B * max (dist x y) (dist (f x) (f y))) :
    ∀ᵐ x ∂μ, ∀ β : ℝ, D/d < β → ∀ C : ℝ,
      Tendsto (badHolderDensity μ f x β C) (𝓝[>] 0) (𝓝 1) := by
  filter_upwards [hbase,image_powers hg hgain] with x hx hp β hβ C
  let γ := min β 1
  have hd' := hD.trans_lt hd
  have hγ : D / d < γ := lt_min hβ ((div_lt_one hd').mpr hd)
  have hγ₀ := (div_nonneg hD hd'.le).trans_lt hγ
  obtain ⟨q,hq,hqd⟩ := exists_rat_btwn
    ((div_lt_iff₀ hγ₀).mpr ((div_lt_iff₀' hd').mp hγ))
  have hq₀ := (div_nonneg hD hγ₀.le).trans_lt hq
  obtain ⟨s,hs,hs'⟩ := exists_between ((div_lt_iff₀' hγ₀).mp hq)
  obtain ⟨L,hL,hl⟩ := hx s hs
  let K := max 1 C + 1
  have hk : 1 < K := lt_add_of_le_of_pos (le_max_left _ _) one_pos
  have hK := zero_lt_one.trans hk
  have hBK := mul_pos hB hK
  have ht : Tendsto (fun r : ℝ => (B*K) * r ^ γ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨small_power hγ₀ (B*K),?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact mul_pos hBK (rpow_pos_of_pos hr _)
  refine density_of_power x hL (rpow_pos_of_pos hBK (q : ℝ)) hs' hl ?_
  filter_upwards [ht.eventually (hp q hq₀ hqd), Ioo_mem_nhdsGT zero_lt_one] with r hr hr'
  rw [Real.rpow_mul hr'.1.le,← Real.mul_rpow hBK.le (rpow_nonneg hr'.1.le _)]
  refine le_trans ?_ (add_le_add le_rfl hr)
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro y hy
  by_cases h : C * dist x y ^ β < dist (f x) (f y)
  · exact Or.inl ⟨hy,h⟩
  right
  have hxy : dist x y ≤ r := by rw [dist_comm]; exact mem_closedBall.mp hy
  rw [mem_preimage,mem_ball,dist_comm,mul_assoc B]
  refine (hctrl x y).trans_lt (mul_lt_mul_of_pos_left (max_lt ?_ ?_) hB)
  · have he : r ≤ r ^ γ := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hr'.1 hr'.2.le
        (show γ ≤ 1 from min_le_right _ _)
    exact (hxy.trans he).trans_lt (lt_mul_of_one_lt_left (rpow_pos_of_pos hr'.1 _) hk)
  · have h₁ : dist x y ^ β ≤ r ^ γ :=
      (rpow_le_rpow dist_nonneg hxy ((div_nonneg hD hd'.le).trans hβ.le)).trans
        (rpow_le_rpow_of_exponent_ge hr'.1 hr'.2.le (min_le_left _ _))
    exact (not_lt.mp h).trans_lt (lt_of_le_of_lt
      (mul_le_mul (le_max_right 1 C) h₁ (rpow_nonneg dist_nonneg _) (le_max_of_le_left zero_le_one))
      (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ one_pos) (rpow_pos_of_pos hr'.1 γ)))

theorem ae_badHolderDensity_of_control (hD : 0 ≤ D) (hd : D < d)
    (hbase : ∀ᵐ x ∂μ, LowerMass μ D x)
    (hg : AEMeasurable g μ) (hgain : ENNReal.ofReal d ≤ lowerHD (μ.map g))
    (hctrl : ∀ x y, dist (g x) (g y) ≤ max (dist x y) (dist (f x) (f y))) :
    ∀ᵐ x ∂μ, ∀ β : ℝ, D/d < β → ∀ C : ℝ,
      Tendsto (badHolderDensity μ f x β C) (𝓝[>] 0) (𝓝 1) := by
  exact ae_badHolderDensity_of_bound hD hd hbase hg hgain one_pos
    (fun x y => by simpa only [one_mul] using hctrl x y)

variable [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

theorem ae_badHolderDensity_one (hD : 0 ≤ D) (hd : D < d)
    (hbase : ∀ᵐ x ∂μ, LowerMass μ D x)
    (hf : Measurable f) (hgain : ENNReal.ofReal d ≤ lowerHD (μ.map f)) :
    ∀ᵐ x ∂μ, ∀ β : ℝ, D/d < β → ∀ C : ℝ,
      Tendsto (badHolderDensity μ f x β C) (𝓝[>] 0) (𝓝 1) :=
  ae_badHolderDensity_of_control hD hd hbase hf.aemeasurable hgain
    (fun _ _ => le_max_right _ _)

theorem ae_badDensity_one (hbase : ∀ᵐ x ∂μ, LowerMass μ D x) (hf : Measurable f)
    (hgain : ENNReal.ofReal D < lowerHD (μ.map f)) :
    ∀ᵐ x ∂μ, ∀ C : ℝ, Tendsto (badDensity μ f x C) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨s,hs,hs'⟩ := exists_between hgain
  have hs₀ := hs'.trans_le le_top
  have hD := (ENNReal.ofReal_lt_iff_lt_toReal (le_max_left 0 D) hs₀.ne).mp
    (by simpa only [ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_right (zero_le : (0:ℝ≥0∞) ≤ ENNReal.ofReal D)] using hs)
  have hl : ∀ᵐ x ∂μ, LowerMass μ (max 0 D) x :=
    hbase.mono fun _ hx u hu => hx u ((le_max_right _ _).trans_lt hu)
  have h := ae_badHolderDensity_one (le_max_left 0 D) hD hl hf
    (by rw [ENNReal.ofReal_toReal hs₀.ne]; exact hs'.le)
  have hd := (le_max_left 0 D).trans_lt hD
  filter_upwards [h] with x hx C
  rw [show badDensity μ f x C = badHolderDensity μ f x 1 C by
    funext r; simp only [badHolderDensity,badDensity,Real.rpow_one]]
  exact hx 1 ((div_lt_one hd).mpr hD) C

theorem Regular.ae_badDensity_one (hvol : Regular μ D L U ρ) (hf : Measurable f)
    (hgain : ENNReal.ofReal D < lowerHD (μ.map f)) :
    ∀ᵐ x ∂μ, ∀ C : ℝ, Tendsto (badDensity μ f x C) (𝓝[>] 0) (𝓝 1) :=
  Oscillation.ae_badDensity_one (.of_forall hvol.lowerMass) hf hgain

theorem Regular.ae_not_approxLipschitz (hvol : Regular μ D L U ρ) (hf : Measurable f)
    (hgain : ENNReal.ofReal D < lowerHD (μ.map f)) :
    ∀ᵐ x ∂μ, ¬ ∃ C : ℝ, Tendsto (badDensity μ f x C) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [hvol.ae_badDensity_one hf hgain] with x hx
  rintro ⟨C,hC⟩
  exact one_ne_zero (tendsto_nhds_unique (hx C) hC)

variable [BorelSpace X] [SecondCountableTopology X]

/-- A gain for the graph measure already suffices for failure estimates
in the target metric alone, with no base term in the numerator. -/
theorem ae_badHolderDensity_one_of_graph (hD : 0 ≤ D) (hd : D < d)
    (hbase : ∀ᵐ x ∂μ, LowerMass μ D x) (hf : Measurable f)
    (hgain : ENNReal.ofReal d ≤ lowerHD (μ.map (fun x => (x,f x)))) :
    ∀ᵐ x ∂μ, ∀ β : ℝ, D/d < β → ∀ C : ℝ,
      Tendsto (badHolderDensity μ f x β C) (𝓝[>] 0) (𝓝 1) :=
  ae_badHolderDensity_of_control hD hd hbase (measurable_id.prodMk hf).aemeasurable hgain
    (fun _ _ => le_rfl)

end
end LedrappierYoung.Oscillation
