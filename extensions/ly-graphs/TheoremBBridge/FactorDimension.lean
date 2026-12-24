module

public import TheoremBBridge.Comparison
public import TheoremBBridge.Mass
public import TheoremBBridge.Uniform
public import SmoothDynamicsErgodic.LowerDimension

/-!
# Lemma 3.2 under a Lipschitz factor

The base need not satisfy a uniform volume estimate. Its lower Hausdorff
dimension gives a power bound at almost every center below the endpoint.
After fixing a conditional block, we impose this extra restriction on the
centers where the projected ball is tested. The threshold radius can depend
on the center. No global regularity of conditional coordinates is used.
-/

@[expose] public section

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

namespace InvariantGraphs

/-- Use the library definition of lower Hausdorff dimension throughout. -/
noncomputable abbrev lowerHD {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) : ℝ≥0∞ := SmoothDynamics.GraphDimension.lowerHD μ

/-- Every positive set meets some member of an almost sure countable cover
in positive measure. -/
private theorem positive_piece {N : Type*} [MeasurableSpace N] {ν : Measure N} {G : ℕ → Set N} {E : Set N}
    (hE : 0 < ν E) (hcov : ∀ᵐ z ∂ν, ∃ n, z ∈ G n) : ∃ n, 0 < ν (E ∩ G n) := by
  have h : ν E ≤ ν (⋃ n, E ∩ G n) := by
    apply measure_mono_ae
    filter_upwards [hcov] with z hz
    obtain ⟨n, hn⟩ := hz
    exact fun he => mem_iUnion.mpr ⟨n, he, hn⟩
  exact exists_measure_pos_of_not_measure_iUnion_null (hE.trans_le h).ne'

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  [MeasurableSpace M] [MeasurableSpace N] [BorelSpace M] [BorelSpace N]
  {m : Measure M} {ν : Measure N} [IsFiniteMeasure m] [IsFiniteMeasure ν]

/-- A power bound at almost every center suffices for the mass distribution
principle. Restrict to a positive piece with a common cutoff and move each
test ball to a good center at the cost of doubling its radius. -/
theorem mass_bound_ae {E : Set N} (hE : MeasurableSet E) (hpos : 0 < ν E)
    {s C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ w ∂ν, ∀ᶠ r : ℝ in 𝓝[>] 0, ν.real (ball w r) ≤ C * r ^ s) :
    ENNReal.ofReal s ≤ dimH E := by
  let R (n : ℕ) := 1 / (n + 1 : ℝ)
  let H (n : ℕ) := {w | ∀ r ∈ Ioo 0 (R n), ν.real (ball w r) ≤ C * r ^ s}
  have hcov : ∀ᵐ w ∂ν, ∃ n, w ∈ H n := by
    filter_upwards [h] with w hw
    obtain ⟨ρ, hρ, hρ'⟩ := (nhdsGT_basis 0).eventually_iff.mp hw
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hρ
    exact ⟨n, fun r hr => hρ' ⟨hr.1, hr.2.trans hn⟩⟩
  obtain ⟨n, hn⟩ := positive_piece hpos hcov
  have hpos' : 0 < ν.restrict (H n) E := by rwa [Measure.restrict_apply hE]
  have hR : 0 < R n := by unfold R; positivity
  apply mass_bound _ _ hpos' s (C * 2 ^ s) _ (half_pos hR)
  intro w r hr hr'
  rw [measureReal_restrict_apply measurableSet_ball]
  rcases (ball w r ∩ H n).eq_empty_or_nonempty with h0 | ⟨z, hz, hzn⟩
  · rw [h0, measureReal_empty]
    positivity
  have hsub : ball w r ∩ H n ⊆ ball z (2 * r) := by
    refine inter_subset_left.trans (ball_subset_ball' ?_)
    have hwz := mem_ball'.mp hz
    linarith
  apply (measureReal_mono hsub).trans
  have hb := hzn (2 * r) ⟨by positivity, by linarith⟩
  rwa [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le, ← mul_assoc] at hb

variable [SecondCountableTopology M]
  {π : N → M} {L : ℝ≥0} {σ : N → Measure N} {τ : M → Measure M}
  {p : N → ℝ} {d δu δb : ℝ}

/-- A finite lower bound on the lower Hausdorff dimension of the base is
enough. In particular the statement can be used with arbitrarily large
finite bounds if the lower Hausdorff dimension is infinite. -/
theorem lemma_3_2_lower (hπ : LipschitzWith L π) (hmap : ν.map π = m)
    (hd : ENNReal.ofReal d ≤ lowerHD m)
    (up : ConditionalLaw ν σ) (base : ConditionalLaw m τ)
    (hp : LabelBound π σ τ p) (D : LocalData ν π σ τ p δu δb)
    (hobs : ∀ᵐ z ∂ν, 0 < p z) :
    ENNReal.ofReal (d + δu - δb) ≤ lowerHD ν := by
  refine le_iInf fun E => le_iInf fun hE => le_iInf fun hpos => ?_
  have hcont : Continuous (fun e : ℝ => ENNReal.ofReal (d - e + (δu - e) - (δb + e))) :=
    ENNReal.continuous_ofReal.comp
      (((continuous_const.sub continuous_id).add (continuous_const.sub continuous_id)).sub
        (continuous_const.add continuous_id))
  have hlim : Tendsto (fun e : ℝ => ENNReal.ofReal (d - e + (δu - e) - (δb + e)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (d + δu - δb))) := by
    simpa only [sub_zero, add_zero] using
      (hcont.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
  obtain ⟨G, hmG, hcov, hblocks⟩ := D.blocks hobs e he
  obtain ⟨n, hn⟩ := positive_piece hpos hcov
  obtain ⟨K, r₀, hK, hr₀, hG⟩ := hblocks n
  have hrestrict : 0 < (ν.restrict (G n)) E := by rwa [Measure.restrict_apply hE]
  let C := max 1 (m.real univ)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hL : 0 ≤ L.val := L.property
  have hvol : ∀ᵐ w ∂ν, ∀ᶠ r : ℝ in 𝓝[>] 0, m.real (ball (π w) r) ≤ C * r ^ (d - e) := by
    apply ae_of_ae_map hπ.continuous.measurable.aemeasurable
      (p := fun x => ∀ᶠ r : ℝ in 𝓝[>] 0, m.real (ball x r) ≤ C * r ^ (d - e))
    rw [hmap]
    exact SmoothDynamicsErgodic.ae_ball_bound_of_lowerHD hd (sub_lt_self _ he)
  apply mass_bound_ae hE hrestrict
    (C := K * 2 ^ (δu - e) * (C * (1 + L.val) ^ (d - e))) (by positivity)
  filter_upwards [ae_restrict_of_ae hvol] with w hw
  obtain ⟨ρ, hρ, hb⟩ := (nhdsGT_basis 0).eventually_iff.mp hw
  have hsmall : 0 < ρ / (1 + L.val) := by positivity
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr₀), Ioo_mem_nhdsGT hsmall] with r hr hr'
  exact block_bound_at up base hπ hmap hp (hmG n) hK hG w r hr.1 hr.2
    (hb ⟨mul_pos (by positivity) hr.1, (lt_div_iff₀' (by positivity)).mp hr'.2⟩)

/-- Lemma 3.2 with the lower Hausdorff dimension of the base, without
a smooth volume, graph assumption, or exact dimensionality of either
ambient measure. -/
theorem lemma_3_2_general (hπ : LipschitzWith L π) (hmap : ν.map π = m)
    (hd : lowerHD m = ENNReal.ofReal d) (hd0 : 0 ≤ d)
    (up : ConditionalLaw ν σ) (base : ConditionalLaw m τ)
    (hp : LabelBound π σ τ p) (D : LocalData ν π σ τ p δu δb)
    (hobs : ∀ᵐ z ∂ν, 0 < p z) :
    ENNReal.ofReal (d + δu - δb) ≤ lowerHD ν := by
  have hval : (lowerHD m).toReal = d := by rw [hd, ENNReal.toReal_ofReal hd0]
  rw [← hval]
  exact lemma_3_2_lower hπ hmap ENNReal.ofReal_toReal_le up base hp D hobs

end InvariantGraphs
