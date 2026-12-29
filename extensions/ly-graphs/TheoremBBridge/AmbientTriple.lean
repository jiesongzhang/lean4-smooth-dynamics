import TheoremBBridge.AmbientPast
import TheoremBBridge.AmbientRefinement
import TheoremBBridge.ProjectionLikelihood

/-!
# The three-label ratio

Adjoin an arbitrary finite test to the two words. The probability of
the three labels is bounded by the product of the three marginals
divided by the two projected conditional masses of the test. The
remaining factors have zero exponential rate at the sampled point.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting

open ProbabilityTheory

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {T : X ≃ X} {μ : Measure X} [IsProbabilityMeasure μ] {D E : Label X}

private theorem price (μ : Measure X) [IsProbabilityMeasure μ] (A : Label X) (P B : ℕ → Block X) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      μ.real (((P n).pair (B n)).cell x) * (B n).mass A.l μ x ≤
      loss n * (P n).mass A.l μ x * μ.real ((B n).cell x) := by
  let t := fun _ : X => ()
  have ht : Measurable t := measurable_const
  have htA : MeasurableSpace.comap t inferInstance ≤ A.alg := by
    rw [show MeasurableSpace.comap t inferInstance = ⊥ from MeasurableSpace.comap_const ()]
    exact bot_le
  have h := ae_likelihood (μ := μ) (I := fun n => (P n).I) (p := fun n => (P n).read)
    (fun n i => (P n).meas (measurableSet_singleton i))
    (A := fun n => (B n).info t) (B := fun n => (B n).info A.l)
    (fun n => by rw [Block.info_eq, Block.info_eq]; exact sup_le_sup htA le_rfl)
    (fun n => (Block.together_meas A.l A.meas _).comap_le)
  filter_upwards [h, ae_all_iff.mpr fun n => Block.chain (μ := μ) ht (B n) (P n),
    ae_all_iff.mpr fun n => Block.chain (μ := μ) A.meas (B n) (P n)] with x hx ht' ha
  filter_upwards [hx] with n hn
  let v := (condExpKernel μ ((B n).info t) x).real ((P n).cell x)
  let w := (condExpKernel μ ((B n).info A.l) x).real ((P n).cell x)
  have htμ : law μ t x = μ := trivial_law μ x
  have he : μ.real (((P n).pair (B n)).cell x) = μ.real ((B n).cell x) * v := by
    rw [Block.pair_cell, inter_comm, ← Block.pair_cell]
    simpa only [Block.mass, htμ] using ht' n
  have hh : (B n).mass A.l μ x * w ≤ (P n).mass A.l μ x := by
    rw [show (B n).mass A.l μ x * w = _ from (ha n).symm]
    exact measureReal_mono (by rw [Block.pair_cell]; exact inter_subset_right)
  calc
    _ = μ.real ((B n).cell x) * v * (B n).mass A.l μ x := by rw [he]
    _ ≤ μ.real ((B n).cell x) * (loss n * w) * (B n).mass A.l μ x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn measureReal_nonneg)
        measureReal_nonneg
    _ = loss n * ((B n).mass A.l μ x * w) * μ.real ((B n).cell x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (loss_pos n).le) measureReal_nonneg

private theorem triple_ineq {p q c u v r s d e l t a : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v)
    (hs : 0 < s) (he : 0 ≤ e)
    (hl : 0 < l) (ht : 0 < t)
    (h₁ : t * (r*d) ≤ l*u*a) (h₂ : a * (s*e) ≤ l*v*c) :
    ((p/u) * (q/v) * (r*s) / (l*l)) * (d*e) ≤ p * (q*c) / t := by
  apply (le_div_iff₀ ht).mpr
  have h : t*(r*d)*(s*e) ≤ l*u*(l*v*c) := by
    refine (mul_le_mul_of_nonneg_right h₁ (mul_nonneg hs.le he)).trans ?_
    rw [mul_assoc (l*u)]
    exact mul_le_mul_of_nonneg_left h₂ (mul_pos hl hu).le
  field_simp
  linarith only [h]

omit [StandardBorelSpace X] in
private theorem cell_pos (μ : Measure X) [IsProbabilityMeasure μ] (P : Block X) :
    ∀ᵐ x ∂μ, 0 < μ.real (P.cell x) := by
  let s (i : P.I) := P.read ⁻¹' {i}
  have h (i : P.I) : ∀ᵐ x ∂μ, x ∈ s i → 0 < μ (s i) := by
    rcases eq_or_ne (μ (s i)) 0 with h | h
    · exact (show ∀ᵐ x ∂μ, x ∉ s i from by
        rw [ae_iff]; simp only [not_not]; exact h).mono fun _ hn he => (hn he).elim
    exact ae_of_all _ fun _ _ => pos_iff_ne_zero.mpr h
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact ENNReal.toReal_pos (hx (P.read x) rfl).ne' (measure_ne_top _ _)

theorem triple_weight (hD : ProjectedCost μ T D) (hE : ProjectedCost μ T.symm E)
    (ht : Ergodic T μ) (hi : Ergodic T.symm μ) (p q : Block X) (C : ℕ → Block X) :
    let P := centeredWord ht.measurable p.meas
    let Q := centeredWord hi.measurable q.meas
    ∀ᵐ x ∂μ, ∃ w : ℕ → ℝ, HasRate w 0 ∧ ∀ᶠ n in atTop,
      w n * ((C n).mass D.l μ x * (C n).mass E.l μ x) ≤
        μ.real ((P n).cell x) * (μ.real ((Q n).cell x) * μ.real ((C n).cell x)) /
          μ.real (((P n).pair ((Q n).pair (C n))).cell x) := by
  intro P Q
  obtain ⟨A,U,_,hU,hA,h₁,h₁'⟩ := hD
  obtain ⟨B,V,_,hV,hB,h₂,h₂'⟩ := hE
  have hq := backward_rate hU hA h₁ ht hi q
  have hu := refined_rate hU hA h₁ ht hi.measurable p
  have hv := refined_rate hV hB h₂ hi ht.measurable q
  filter_upwards [projected_pair h₁' hq C, projected_single h₂' C,
    price μ A P (fun n => (Q n).pair (C n)), price μ B Q C, hu, hv,
    centeredWord_rates ht hi.measurable p.meas, centeredWord_rates hi ht.measurable q.meas,
    ae_all_iff.mpr fun n => cell_pos μ ((P n).pair ((Q n).pair (C n)))]
    with x hr hs h₃ h₄ hux hvx hp hq' hpos
  obtain ⟨r,hr,hr'⟩ := hr
  obtain ⟨s,hs,hs'⟩ := hs
  have hw := (((hp.2.div hux).mul (hq'.2.div hvx)).mul (hr.mul hs)).div (loss_rate.mul loss_rate)
  simp only [sub_self, zero_add] at hw
  refine ⟨_, hw, ?_⟩
  filter_upwards [hp.2.1,hq'.2.1,hux.1,hvx.1,hs.1,hr',hs',h₃,h₄]
    with n hpn hqn hun hvn hsn hrn' hsn' h₃n h₄n
  exact triple_ineq hpn hqn hun hvn hsn measureReal_nonneg
    (loss_pos n) (hpos n)
    ((mul_le_mul_of_nonneg_left hrn' measureReal_nonneg).trans h₃n)
    ((mul_le_mul_of_nonneg_left hsn' measureReal_nonneg).trans h₄n)

end InvariantGraphs.TwoSided.Counting
