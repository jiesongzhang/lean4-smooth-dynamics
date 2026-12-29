import TheoremBBridge.AmbientUpper

/-!
# Likelihood estimates under a projected label

Positive conditional mass of the second label lets us reveal it at
a fixed cost. The likelihood bound for arbitrary finite observations
then costs only a polynomial, even if we first reveal an additional
word whose conditional mass decays subexponentially.
-/

open MeasureTheory ProbabilityTheory Filter Set
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.GrowthTransport LedrappierYoung
open scoped Topology

namespace InvariantGraphs.TwoSided.Counting

variable {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {A D : Label X} {Q : ℕ → Block X}

private def joint (A D : Label X) : Label X :=
  ⟨A.Y × D.Y, inferInstance, inferInstance, fun x => (A.l x, D.l x), A.meas.prodMk D.meas⟩

omit [StandardBorelSpace X] in
private theorem joint_alg (A D : Label X) : (joint A D).alg = A.alg ⊔ D.alg :=
  MeasurableSpace.comap_prodMk _ _

private theorem reveal_joint (A D : Label X) :
    ∀ᵐ x ∂μ, ∀ U : Block X, (A.law μ x).real {y | D.l y = D.l x} *
      U.mass (joint A D).l μ x ≤ U.mass A.l μ x := by
  have hle : A.alg ≤ (joint A D).alg := by rw [joint_alg]; exact le_sup_left
  filter_upwards [ae_same_label (μ := μ) A.meas, ae_real_inter_fiber (μ := μ)
    (a := A.l) (joint A D).meas hle] with x hx he U
  have hf : {y | (joint A D).l y = (joint A D).l x} =ᵐ[law μ A.l x] {y | D.l y = D.l x} := by
    filter_upwards [hx] with y hy
    simp [joint, hy]
  specialize he (U.cell x) (U.meas (measurableSet_singleton _))
  rw [measureReal_congr hf] at he
  exact le_trans he.symm.le (measureReal_mono inter_subset_left)

private theorem observed_likelihood (A D : Label X) (C : ℕ → Block X) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, (C n).mass D.l μ x ≤
      ((n : ℝ) + 1)^2 * (C n).mass (joint A D).l μ x :=
  ae_likelihood (μ := μ) (I := fun n => (C n).I) (p := fun n => (C n).read)
    (fun n i => (C n).meas (measurableSet_singleton i))
    (A := fun _ => D.alg) (B := fun _ => (joint A D).alg)
    (fun _ => by rw [joint_alg]; exact le_sup_right) (fun _ => (joint A D).le)

/-- The observation can have arbitrary alphabet growth. -/
theorem projected_single
    (hobs : ∀ᵐ x ∂μ, 0 < (A.law μ x).real {y | D.l y = D.l x})
    (C : ℕ → Block X) :
    ∀ᵐ x ∂μ, ∃ w : ℕ → ℝ, HasRate w 0 ∧ ∀ᶠ n in atTop,
      w n * (C n).mass D.l μ x ≤ (C n).mass A.l μ x := by
  filter_upwards [hobs, reveal_joint (μ := μ) A D, observed_likelihood (μ := μ) A D C]
    with x hx h₁ h₂
  let p := (A.law μ x).real {y | D.l y = D.l x}
  refine ⟨fun n => p / ((n : ℝ) + 1)^2, ?_, ?_⟩
  · simpa only [sub_zero] using (hasRate_const hx).div polynomial_loss_rate
  filter_upwards [h₂] with n hn
  refine le_trans ?_ (h₁ (C n))
  change p / _ * _ ≤ p * _
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc, mul_comm _ (((n : ℝ) + 1)^2)]
  exact mul_le_mul_of_nonneg_left hn hx.le

/-- The same comparison survives adjoining a word of conditional rate zero.
The two likelihood bounds are applied to different observations. -/
theorem projected_pair
    (hobs : ∀ᵐ x ∂μ, 0 < (A.law μ x).real {y | D.l y = D.l x})
    (hq : ∀ᵐ x ∂μ, HasRate (fun n => (Q n).mass A.l μ x) 0) (C : ℕ → Block X) :
    ∀ᵐ x ∂μ, ∃ w : ℕ → ℝ, HasRate w 0 ∧ ∀ᶠ n in atTop,
      w n * (C n).mass D.l μ x ≤ ((Q n).pair (C n)).mass A.l μ x := by
  let J := joint A D
  have h₁ := ae_likelihood (μ := μ) (I := fun n => (Q n).I) (p := fun n => (Q n).read)
    (fun n i => (Q n).meas (measurableSet_singleton i)) (A := fun _ => A.alg)
    (B := fun _ => J.alg) (fun _ => by unfold J; rw [joint_alg]; exact le_sup_left)
    (fun _ => J.le)
  have h₂ := ae_likelihood (μ := μ) (I := fun n => (C n).I) (p := fun n => (C n).read)
    (fun n i => (C n).meas (measurableSet_singleton i)) (A := fun _ => D.alg)
    (B := fun n => (Q n).info J.l)
    (fun n => by
      rw [Block.info_eq]
      exact le_sup_of_le_left (show D.alg ≤ J.alg by unfold J; rw [joint_alg]; exact le_sup_right))
    (fun n => (Block.together_meas J.l J.meas _).comap_le)
  filter_upwards [hobs, hq, reveal_joint (μ := μ) A D, h₁, h₂,
    ae_all_iff.mpr fun n => Block.chain (μ := μ) J.meas (Q n) (C n)] with x hx hr he hu hv hs
  let p := (A.law μ x).real {y | D.l y = D.l x}
  let L (n : ℕ) := ((n : ℝ) + 1)^2
  refine ⟨fun n => p * ((Q n).mass A.l μ x / L n) / L n, ?_, ?_⟩
  · simpa only [sub_zero, add_zero] using
      ((hasRate_const hx).mul (hr.div polynomial_loss_rate)).div polynomial_loss_rate
  filter_upwards [hu, hv] with n hn hm
  have hp : 0 < L n := by unfold L; positivity
  have hu' : (Q n).mass A.l μ x / L n ≤ (Q n).mass J.l μ x :=
    (div_le_iff₀' hp).mpr hn
  have hv' : (C n).mass D.l μ x / L n ≤
      (condExpKernel μ ((Q n).info J.l) x).real ((C n).cell x) := (div_le_iff₀' hp).mpr hm
  refine le_trans ?_ (he ((Q n).pair (C n)))
  change p * _ / L n * _ ≤ p * (((Q n).pair (C n)).mass J.l μ x)
  rw [hs n, div_mul_eq_mul_div, mul_assoc, mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hu' hv' (div_nonneg ((C n).mass_nonneg _ _) hp.le)
      ((Q n).mass_nonneg _ _)) hx.le

end InvariantGraphs.TwoSided.Counting
