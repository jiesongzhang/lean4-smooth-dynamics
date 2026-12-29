import TheoremBBridge.ApproxDensity
import PesinBridge.GraphBallDistribution

/-!
# An approximate regularity obstruction with no volume hypothesis

On an arbitrary separable metric base, a Hausdorff dimension bound
gives lower ball masses at arbitrarily small scales. This suffices for
the upper density of failures to be one. The regular-volume version
gives a limit.
-/

open Set Metric MeasureTheory Filter Real
open scoped Topology ENNReal
open SmoothDynamics.GraphDimension

namespace LedrappierYoung.Oscillation
noncomputable section

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → Y} {D d p : ℝ}

/-- If the ambient Hausdorff dimension is strictly below p, a bound by
the p-th power at all small radii can hold only on a null set. -/
theorem ae_frequent_mass (μ : Measure X) [IsFiniteMeasure μ]
    (hd : dimH (univ : Set X) < ENNReal.ofReal p) :
    ∀ᵐ x ∂μ, ∃ᶠ r : ℝ in 𝓝[>] 0, r ^ p < μ.real (closedBall x r) := by
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let A := fun r : ℝ => {x | μ.real (closedBall x r) ≤ r ^ p}
  let P := fun n : ℕ => {x | ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < ε n → x ∈ A q}
  have hA (r : ℝ) : MeasurableSet (A r) := by
    have hm : Measurable fun x => μ (closedBall x r) :=
      measurable_measure_prodMk_left (ν := μ)
        (show MeasurableSet {z : X × X | dist z.2 z.1 ≤ r} from
          measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)
    exact measurableSet_le hm.ennreal_toReal measurable_const
  have hP (n : ℕ) : MeasurableSet (P n) := by
    simp only [P, ofPred_forall]
    exact .iInter fun q => .iInter fun _ => .iInter fun _ => hA q
  have hall : ∀ᵐ x ∂μ, ∀ n, x ∉ P n := by
    apply ae_all_iff.mpr
    intro n
    rw [ae_iff]
    simp only [not_not,Set.ofPred_mem_eq]
    by_contra hne
    apply hd.not_ge
    refine InvariantGraphs.le_dimH_of_block_ball_bound (μ := μ) measurable_id (hP n)
      (C := 1) (ε := ε n) one_pos (by unfold ε; positivity) ?_ ?_
    · intro x hx q hq hq'
      rw [one_mul]
      exact (measureReal_mono inter_subset_left).trans (hx q hq hq')
    · simpa using (pos_iff_ne_zero.mpr hne)
  filter_upwards [hall] with x hx
  intro h
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhdsWithin_iff.mp h
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  apply hx n
  intro q hq hq'
  refine le_of_not_gt (hδ' ⟨?_,hq⟩)
  rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hq]
  exact hq'.trans hn

omit [BorelSpace X] [SecondCountableTopology X] [SecondCountableTopology Y] in
private theorem frequent_of_powers {x : X} {β q : ℝ} (hβ : 0 < β) (hp : p < β*q)
    (hf : AEMeasurable f μ)
    (hb : ∃ᶠ r : ℝ in 𝓝[>] 0, r ^ p < μ.real (closedBall x r))
    (hu : ∀ᶠ R : ℝ in 𝓝[>] 0, (μ.map f).real (ball (f x) R) ≤ R ^ q)
    (C a : ℝ) (ha : a < 1) :
    ∃ᶠ r : ℝ in 𝓝[>] 0, a < badHolderDensity μ f x β C r := by
  let K := max 1 C + 1
  have hK : 0 < K := zero_lt_one.trans (lt_add_of_le_of_pos (le_max_left _ _) one_pos)
  have hlim (u : ℝ) {v : ℝ} (hv : 0 < v) :
      Tendsto (fun r : ℝ => u * r ^ v) (𝓝[>] 0) (𝓝 0) := by
    have hh := (Real.continuousAt_rpow_const (0:ℝ) v (.inr hv.le)).continuousWithinAt
      (s := Ioi (0:ℝ))
    simpa [Real.zero_rpow hv.ne'] using hh.tendsto.const_mul u
  have ht : Tendsto (fun r : ℝ => K * r ^ β) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hlim K hβ,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact mul_pos hK (rpow_pos_of_pos hr _)
  have he := (hlim (K ^ q) (sub_pos.mpr hp)).eventually (gt_mem_nhds (sub_pos.mpr ha))
  refine (hb.and_eventually (he.and ((ht.eventually hu).and self_mem_nhdsWithin))).mono ?_
  rintro r ⟨hr,he',hu',hr₀⟩
  change 0 < r at hr₀
  let A := closedBall x r ∩ {y | C * dist x y ^ β < dist (f x) (f y)}
  have hsub : closedBall x r ⊆ A ∪ f ⁻¹' ball (f x) (K * r ^ β) := by
    intro y hy
    by_cases h : C * dist x y ^ β < dist (f x) (f y)
    · exact Or.inl ⟨hy,h⟩
    right
    have hxy : dist x y ≤ r := by rw [dist_comm]; exact mem_closedBall.mp hy
    rw [mem_preimage,mem_ball,dist_comm]
    refine (not_lt.mp h).trans_lt (lt_of_le_of_lt
      (mul_le_mul (le_max_right 1 C) (rpow_le_rpow dist_nonneg hxy hβ.le)
        (rpow_nonneg dist_nonneg _) (le_max_of_le_left zero_le_one)) ?_)
    exact mul_lt_mul_of_pos_right (lt_add_of_pos_right _ one_pos) (rpow_pos_of_pos hr₀ _)
  have hmass := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  rw [measureReal_def,Measure.map_apply_of_aemeasurable hf measurableSet_ball] at hu'
  have hl : (K * r ^ β) ^ q < (1-a) * μ.real (closedBall x r) := by
    rw [Real.mul_rpow hK.le (rpow_nonneg hr₀.le _),← Real.rpow_mul hr₀.le]
    have ht' : K ^ q * r ^ (β*q-p) < 1-a := he'
    rw [Real.rpow_sub hr₀,← mul_div_assoc,div_lt_iff₀ (rpow_pos_of_pos hr₀ _)] at ht'
    exact ht'.trans (mul_lt_mul_of_pos_left hr (sub_pos.mpr ha))
  change a < μ.real A / μ.real (closedBall x r)
  rw [lt_div_iff₀ ((rpow_pos_of_pos hr₀ _).trans hr)]
  have hh := hmass.trans_lt (add_lt_add_of_le_of_lt le_rfl (hu'.trans_lt hl))
  linarith only [hh]

/-- Every Hölder exponent above the dimension ratio has failure sets
of upper density one, without doubling or absolute continuity. -/
theorem ae_frequent_badHolderDensity (hD : 0 ≤ D) (hd : 0 < d)
    (hX : dimH (univ : Set X) ≤ ENNReal.ofReal D) (hf : AEMeasurable f μ)
    (hgain : ENNReal.ofReal d ≤ lowerHD (μ.map f)) :
    ∀ᵐ x ∂μ, ∀ β : ℝ, D/d < β → ∀ C a : ℝ, a < 1 →
      ∃ᶠ r : ℝ in 𝓝[>] 0, a < badHolderDensity μ f x β C r := by
  have hsrc := ae_all_iff.mpr fun p : ℚ =>
    ae_all_iff.mpr fun hp : D < (p : ℝ) =>
      ae_frequent_mass μ (hX.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hD).mpr hp))
  have htar := ae_all_iff.mpr fun q : ℚ =>
    ae_all_iff.mpr fun hq : 0 < (q : ℝ) =>
      ae_all_iff.mpr fun hqd : (q : ℝ) < d =>
        ae_of_ae_map hf (SmoothDynamicsErgodic.ae_ball_bound_of_lt_lowerHD hq.le
          (((ENNReal.ofReal_lt_ofReal_iff hd).mpr hqd).trans_le hgain))
  filter_upwards [hsrc,htar] with x hx hy β hβ
  have hβ₀ := (div_nonneg hD hd.le).trans_lt hβ
  obtain ⟨q,hq,hqd⟩ := exists_rat_btwn ((div_lt_iff₀ hβ₀).mpr ((div_lt_iff₀' hd).mp hβ))
  obtain ⟨p,hp,hpq⟩ := exists_rat_btwn ((div_lt_iff₀' hβ₀).mp hq)
  exact frequent_of_powers hβ₀ hpq hf (hx p hp) (hy q ((div_nonneg hD hβ₀.le).trans_lt hq) hqd)

/-- Strict dimension gain rules out approximate Lipschitz regularity.
The constant may depend on the center. -/
theorem ae_not_approxLipschitz_of_gain (hf : AEMeasurable f μ)
    (hgain : dimH (univ : Set X) < lowerHD (μ.map f)) :
    ∀ᵐ x ∂μ, ¬ ∃ C : ℝ, Tendsto (badDensity μ f x C) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨s,hs,hs'⟩ := exists_between hgain
  have ht := (hgain.trans_le le_top).ne
  have ht' := (hs'.trans_le le_top).ne
  have hd := (ENNReal.toReal_lt_toReal ht ht').mpr hs
  have hd' := ENNReal.toReal_nonneg.trans_lt hd
  have h := ae_frequent_badHolderDensity ENNReal.toReal_nonneg hd'
    (hf := hf) (by rw [ENNReal.ofReal_toReal ht]) (by rw [ENNReal.ofReal_toReal ht']; exact hs'.le)
  filter_upwards [h] with x hx
  rintro ⟨C,hC⟩
  rw [show badDensity μ f x C = badHolderDensity μ f x 1 C by
    funext r; simp only [badHolderDensity,badDensity,Real.rpow_one]] at hC
  obtain ⟨r,hr,hr'⟩ := ((hx 1 ((div_lt_one hd').mpr hd) C (1/2) (by norm_num)).and_eventually
    (hC.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))).exists
  exact hr.not_ge hr'.le

end
end LedrappierYoung.Oscillation
