import LedrappierYoung.Insertion

/-!
# Removing one-sided conditioning from finite rectangles

For a full word P assume that the mass exponents with and without
conditioning coincide. A coarsening D may have a quite different exponent.
If its conditional exponent exists, the same exponent holds after retaining
any part of the conditioning, even one that changes with the word length.

Apply this twice, first forgetting one past entirely, then remembering
the other half of the rectangle. Neither independence nor a bounded
density of the joining with respect to a product is required.
-/

open MeasureTheory ProbabilityTheory Filter Set
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.GrowthTransport LedrappierYoung
open scoped Topology

namespace InvariantGraphs.TwoSided

variable {X Y : Type} [mX : MeasurableSpace X] [StandardBorelSpace X]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {a : X → Y}

/-- The conditional measure for a constant label is the original probability. -/
theorem trivial_law (μ : Measure X) [IsProbabilityMeasure μ] (x : X) :
    law μ (fun _ : X => ()) x = μ := by
  ext s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have h := ErgodicTheory.Entropy.integral_condExpKernel_toReal (μ := μ)
    (show Measurable (fun _ : X => ()) from measurable_const).comap_le hs
  change (∫ y, (law μ (fun _ : X => ()) y s).toReal ∂μ) = _ at h
  have hc (y : X) : law μ (fun _ : X => ()) y = law μ (fun _ : X => ()) x :=
    law_eq_of_label_eq rfl
  simp_rw [hc] at h
  rwa [integral_const, probReal_univ, one_smul] at h

private theorem between_rates {p q d u : ℕ → ℝ} {P D : ℝ}
    (hp : HasRate p P) (hq : HasRate q P) (hd : HasRate d D)
    (h₁ : ∀ᶠ n in atTop, p n * d n ≤ ((n : ℝ) + 1)^2 * q n * (((n : ℝ) + 1)^2 * u n))
    (h₂ : ∀ᶠ n in atTop, u n ≤ ((n : ℝ) + 1)^2 * d n) :
    HasRate u D := by
  let C (n : ℕ) := ((n : ℝ) + 1)^2
  have hc : HasRate C 0 := polynomial_loss_rate
  have low := RateBridge.rate_div (hp.mul hd) ((hc.mul hq).mul hc)
  have high := hc.mul hd
  rw [show P + D - (0 + P + 0) = D by ring] at low
  rw [zero_add] at high
  have hlow : ∀ᶠ n in atTop, p n * d n / (C n * q n * C n) ≤ u n := by
    filter_upwards [h₁, hc.1, hq.1] with n hn hcn hqn
    rw [div_le_iff₀' (mul_pos (mul_pos hcn hqn) hcn), mul_assoc (C n * q n)]
    exact hn
  have hu := (low.1.and hlow).mono fun _ h => h.1.trans_le h.2
  refine ⟨hu, tendsto_of_tendsto_of_tendsto_of_le_of_le' low.2 high.2 ?_ ?_⟩
  · filter_upwards [low.1, hlow] with n hn h
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn h) (by positivity)
  · filter_upwards [hu, h₂] with n hn h
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn h) (by positivity)

/-- Passing to an arbitrary smaller conditioning algebra preserves the
coarse mass exponent if revealing the full label costs no exponential
factor for the fine word. The smaller algebra may depend on n. -/
theorem forget {P D : ℕ → Block X} {p d : ℝ} (ha : Measurable a)
    (hDP : ∀ n, (D n).Coarser (P n))
    (hp : ∀ᵐ x ∂μ, HasRate (fun n => μ.real ((P n).cell x)) p)
    (hq : ∀ᵐ x ∂μ, HasRate (fun n => (P n).mass a μ x) p)
    (hd : ∀ᵐ x ∂μ, HasRate (fun n => (D n).mass a μ x) d)
    {B : ℕ → MeasurableSpace X} (hB : ∀ n, B n ≤ mY.comap a) :
    ∀ᵐ x ∂μ, HasRate (fun n => (condExpKernel μ (B n) x).real ((D n).cell x)) d := by
  let t := fun _ : X => ()
  have ht : Measurable t := measurable_const
  have htB (n : ℕ) : MeasurableSpace.comap t inferInstance ≤ B n := by
    rw [show MeasurableSpace.comap t inferInstance = ⊥ from MeasurableSpace.comap_const ()]
    exact bot_le
  have h₀ := ae_likelihood (μ := μ) (I := fun n => (D n).I) (p := fun n => (D n).read)
    (fun n i => (D n).meas (measurableSet_singleton i)) (B := B) htB
    (fun n => (hB n).trans ha.comap_le)
  have h₁ := ae_likelihood (μ := μ) (I := fun n => (P n).I) (p := fun n => (P n).read)
    (fun n i => (P n).meas (measurableSet_singleton i))
    (A := fun n => (D n).info t) (B := fun n => (D n).info a)
    (fun n => by rw [Block.info_eq, Block.info_eq]; exact sup_le_sup ((htB n).trans (hB n)) le_rfl)
    (fun n => (Block.together_meas a ha _).comap_le)
  have h₂ := ae_likelihood (μ := μ) (I := fun n => (D n).I) (p := fun n => (D n).read)
    (fun n i => (D n).meas (measurableSet_singleton i))
    (A := B) (B := fun _ => mY.comap a) hB (fun _ => ha.comap_le)
  filter_upwards [hp, hq, hd, h₀, h₁, h₂,
    ae_all_iff.mpr fun n => Block.chain (μ := μ) ht (D n) (P n),
    ae_all_iff.mpr fun n => Block.chain (μ := μ) ha (D n) (P n)]
      with x hx hy hz h₀x h₁x h₂x htx hax
  have htμ : law μ t x = μ := trivial_law μ x
  refine between_rates hx hy hz ?_ h₂x
  filter_upwards [h₀x, h₁x] with n hn h
  have e := htx n
  have f := hax n
  rw [Block.mass_of_coarser (hDP n)] at e f
  change (law μ t x).real ((D n).cell x) ≤ _ at hn
  let C := ((n : ℝ) + 1)^2
  let u := (condExpKernel μ (B n) x).real ((D n).cell x)
  let v := (condExpKernel μ ((D n).info t) x).real ((P n).cell x)
  let w := (condExpKernel μ ((D n).info a) x).real ((P n).cell x)
  change μ.real ((P n).cell x) * _ ≤ _
  have e' : μ.real ((P n).cell x) = (D n).mass t μ x * v := by
    rw [← e, Block.mass, htμ]
  calc
    _ = ((D n).mass t μ x * v) * (D n).mass a μ x := by rw [e']
    _ ≤ (C * u * (C * w)) * (D n).mass a μ x :=
      mul_le_mul_of_nonneg_right (mul_le_mul hn h measureReal_nonneg
        (mul_nonneg (sq_nonneg _) measureReal_nonneg)) measureReal_nonneg
    _ = C * (P n).mass a μ x * (C * u) := by rw [f]; unfold w; ring

/-- Two transversely conditioned observations. The forward block U is
read from the second label b. This triangular condition suffices. -/
theorem pair_rate {Z : Type} [mZ : MeasurableSpace Z] [StandardBorelSpace Z]
    {b : X → Z} {P Q U V : ℕ → Block X} {p q d e : ℝ}
    (ha : Measurable a) (hb : Measurable b)
    (hU : ∀ n, (U n).Coarser (P n)) (hV : ∀ n, (V n).Coarser (Q n))
    (hu : ∀ n, (U n).space.comap (U n).read ≤ mZ.comap b)
    (hp : ∀ᵐ x ∂μ, HasRate (fun n => μ.real ((P n).cell x)) p)
    (hp' : ∀ᵐ x ∂μ, HasRate (fun n => (P n).mass a μ x) p)
    (hq : ∀ᵐ x ∂μ, HasRate (fun n => μ.real ((Q n).cell x)) q)
    (hq' : ∀ᵐ x ∂μ, HasRate (fun n => (Q n).mass b μ x) q)
    (hd : ∀ᵐ x ∂μ, HasRate (fun n => (U n).mass a μ x) d)
    (he : ∀ᵐ x ∂μ, HasRate (fun n => (V n).mass b μ x) e) :
    ∀ᵐ x ∂μ, HasRate (fun n => μ.real (((U n).pair (V n)).cell x)) (d + e) := by
  let t := fun _ : X => ()
  have ht : Measurable t := measurable_const
  have ht' {W : Type} [mW : MeasurableSpace W] (c : X → W) :
      MeasurableSpace.comap t inferInstance ≤ mW.comap c := by
    rw [show MeasurableSpace.comap t inferInstance = ⊥ from MeasurableSpace.comap_const ()]
    exact bot_le
  have h₁ := forget ha hU hp hp' hd (B := fun _ => MeasurableSpace.comap t inferInstance)
    (fun _ => ht' a)
  have h₂ := forget hb hV hq hq' he (B := fun n => (U n).info t)
    (fun n => by rw [Block.info_eq]; exact sup_le (ht' b) (hu n))
  filter_upwards [h₁, h₂, ae_all_iff.mpr fun n => Block.chain (μ := μ) ht (U n) (V n)]
    with x h₁x h₂x hx
  have hmass (n : ℕ) : μ.real (((U n).pair (V n)).cell x) =
      (U n).mass t μ x * (condExpKernel μ ((U n).info t) x).real ((V n).cell x) := by
    rw [← hx n, Block.mass, show law μ t x = μ from trivial_law μ x]
  simp_rw [hmass]
  exact h₁x.mul h₂x

end InvariantGraphs.TwoSided
