module

public import PesinBridge.GraphBall

/-!
# Dimension from a graph estimate on successive scales

Even if the graph estimate is only available on a countable cover by
measurable blocks, one can refine each block to uniformize the small-scale
upper bound on the base mass. There is no density theorem in this argument.
-/

@[expose] public section

open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal MeasureTheory
open SmoothDynamics.GraphDimension SmoothDynamics.TransverseDimension

namespace InvariantGraphs

variable {X Y : Type*} [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {μ : Measure X} [IsFiniteMeasure μ] {φ : X → Y}

/-- A mass distribution estimate only on geometric scales suffices. -/
theorem le_dimH_of_geometric_block (hφ : Measurable φ) {P : Set X} (hP : MeasurableSet P)
    {b D t : ℝ} (hb : 0 < b) (hb' : b < 1) (hD : 0 < D) {N : ℕ}
    (h : ∀ n ≥ N, ∀ x ∈ P,
      μ.real ((φ ⁻¹' closedBall (φ x) (b ^ n)) ∩ P) ≤ D * (b ^ n) ^ t)
    {A : Set Y} (hA : 0 < μ ((φ ⁻¹' A) ∩ P)) : ENNReal.ofReal t ≤ dimH A := by
  by_cases ht : 0 ≤ t
  · apply le_dimH_of_block_ball_bound hφ hP
      (C := D * (b⁻¹) ^ t) (ε := b ^ N) (by positivity) (by positivity) _ hA
    intro x hx q hq hq'
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one hq
      (hq'.le.trans (pow_le_one₀ hb.le hb'.le)) hb hb'
    have hN : N ≤ n := by
      by_contra! hlt
      exact hn.not_ge (hq'.le.trans (pow_le_pow_of_le_one hb.le hb'.le hlt))
    have hle : b ^ n ≤ b⁻¹ * (q : ℝ) := by
      rw [inv_mul_eq_div, le_div_iff₀ hb, ← pow_succ]
      exact hn.le
    refine (measureReal_mono (inter_subset_inter
      (preimage_mono (closedBall_subset_closedBall hn')) (Subset.refl P))).trans ?_
    refine (h n hN x hx).trans ?_
    rw [mul_assoc, ← Real.mul_rpow (by positivity : 0 ≤ b⁻¹) hq.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle ht) hD.le
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge ht)]
    exact zero_le

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    {c d q C : ℝ} {E : ℕ → Set X}

/-- A mass ratio of order `r^q` along `r = exp (-c n)` yields a gain of
`q` over the lower local dimension of the base. Neither a projection nor
injectivity, compactness, or the Besicovitch property is required. -/
theorem lowerHD_graph_of_window (hφ : Measurable φ) (hc : 0 < c)
    (hd : ∀ᵐ x ∂μ, LowerExponent (fun r => μ.real (closedBall x r)) d)
    (hC : 0 < C) (hE : ∀ N, MeasurableSet (E N)) (hcov : ∀ᵐ x ∂μ, ∃ N, x ∈ E N)
    (hwin : ∀ N, ∀ n ≥ N, ∀ x ∈ E N,
      μ.real ((φ ⁻¹' closedBall (φ x) (Real.exp (-c * n))) ∩ E N) ≤
        Real.exp (-q * c * n) * μ.real (closedBall x (C * Real.exp (-c * n)))) :
    ENNReal.ofReal (d + q) ≤ lowerHD (μ.map φ) := by
  let b := Real.exp (-c)
  have hb : 0 < b := Real.exp_pos _
  have hb' : b < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hr (n : ℕ) : Real.exp (-c * n) = b ^ n := by
    rw [mul_comm, Real.exp_nat_mul]
  have ht : Tendsto (fun n : ℕ => C * b ^ n) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb').const_mul C,
      .of_forall fun _ => mul_pos hC (pow_pos hb _)⟩
  have hlim : Tendsto (fun u : ℝ => u + q) (𝓝[<] d) (𝓝 (d + q)) :=
    (show Tendsto (fun u : ℝ => u) (𝓝[<] d) (𝓝 d) from
      tendsto_id'.mpr nhdsWithin_le_nhds).add_const q
  apply le_of_tendsto (ENNReal.tendsto_ofReal hlim)
  filter_upwards [self_mem_nhdsWithin] with u hu
  let P := fun i : ℕ × ℕ => E i.1 ∩ {x | ∀ n ≥ i.2,
    μ.real (closedBall x (C * b ^ n)) ≤ (C * b ^ n) ^ u}
  have hP (i : ℕ × ℕ) : MeasurableSet (P i) := by
    apply (hE _).inter
    simp only [ofPred_forall]
    refine .iInter fun n => .iInter fun _ => ?_
    have hm : Measurable fun x => μ (closedBall x (C * b ^ n)) :=
      measurable_measure_prodMk_left (ν := μ) (s := {p : X × X | dist p.2 p.1 ≤ C * b ^ n})
        (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)
    exact measurableSet_le hm.ennreal_toReal measurable_const
  have hcov' : ∀ᵐ x ∂μ, ∃ i, x ∈ P i := by
    filter_upwards [hd, hcov] with x hx hxe
    obtain ⟨N, hN⟩ := hxe
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (ht.eventually (eventually_le_rpow_of_lowerExponent hx hu))
    exact ⟨(N, M), hN, hM⟩
  refine le_iInf fun A => le_iInf fun hA => le_iInf fun ha => ?_
  rw [Measure.map_apply hφ hA] at ha
  have hmass : μ (φ ⁻¹' A) ≤ μ (⋃ i, (φ ⁻¹' A) ∩ P i) := by
    apply measure_mono_ae
    filter_upwards [hcov'] with x hx
    obtain ⟨i, hi⟩ := hx
    exact fun hxA => mem_iUnion_of_mem i ⟨hxA, hi⟩
  obtain ⟨i, hi⟩ := exists_measure_pos_of_not_measure_iUnion_null (ha.trans_le hmass).ne'
  apply le_dimH_of_geometric_block hφ (hP i) hb hb' (D := C ^ u) (by positivity)
    (N := max i.1 i.2) _ hi
  intro n hn x hx
  have he := hwin i.1 n ((le_max_left _ _).trans hn) x hx.1
  have eq : Real.exp (-q * c * n) = (b ^ n) ^ q := by
    rw [← hr, ← Real.exp_mul]
    congr 1
    ring
  rw [hr, eq] at he
  have hsub : P i ⊆ E i.1 := inter_subset_left
  refine (measureReal_mono (inter_subset_inter (Subset.refl _) hsub)).trans ?_
  refine (he.trans (mul_le_mul_of_nonneg_left (hx.2 n ((le_max_right _ _).trans hn))
    (by positivity))).trans_eq ?_
  rw [Real.mul_rpow hC.le (by positivity), Real.rpow_add (by positivity)]
  ring

end InvariantGraphs
