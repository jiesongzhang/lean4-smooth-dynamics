import TheoremBBridge.BlockProduct
import TheoremBBridge.WordRate

/-!
# The ordinary rate determines the rate given a different past

The two observations may be unrelated. First condition a coarsening
on the full past of the joint process, using the likelihood comparison
for the remaining information. Then forget the past of the predicted
process. No assumption about entropy generation is necessary.
-/

open MeasureTheory ProbabilityTheory Filter Set
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.GrowthTransport SmoothDynamics.Subordinate LedrappierYoung
open InvariantGraphs.PartitionBridge
open scoped Topology

namespace InvariantGraphs.TwoSided

variable {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {a : X → Y}

private theorem condition_sandwich {p q d u : ℕ → ℝ} {P D : ℝ}
    (hp : HasRate p P) (hq : HasRate q P) (hd : HasRate d D)
    (h₁ : ∀ᶠ n in atTop, d n ≤ ((n : ℝ) + 1)^2 * u n)
    (h₂ : ∀ᶠ n in atTop, p n * u n ≤ ((n : ℝ) + 1)^2 * q n * d n) :
    HasRate u D := by
  let C (n : ℕ) := ((n : ℝ) + 1)^2
  have hc : HasRate C 0 := polynomial_loss_rate
  have low := RateBridge.rate_div hd hc
  have high := RateBridge.rate_div ((hc.mul hq).mul hd) hp
  rw [sub_zero] at low
  rw [show 0 + P + D - P = D by ring] at high
  have hl : ∀ᶠ n in atTop, d n / C n ≤ u n := by
    filter_upwards [hc.1, h₁] with n hn h
    exact (div_le_iff₀' hn).mpr h
  have hpos := (low.1.and hl).mono fun _ h => h.1.trans_le h.2
  refine ⟨hpos, tendsto_of_tendsto_of_tendsto_of_le_of_le' low.2 high.2 ?_ ?_⟩
  · filter_upwards [low.1, hl] with n hn h
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn h) (by positivity)
  · filter_upwards [hpos, hp.1, h₂] with n hn hn' h
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn ((le_div_iff₀' hn').mpr h)) (by positivity)

/-- A coarsening with an ordinary mass exponent keeps it after
conditioning, provided the full word keeps its own mass exponent. -/
theorem condition {P D : ℕ → Block X} {p d : ℝ} (ha : Measurable a)
    (hDP : ∀ n, (D n).Coarser (P n))
    (hp : ∀ᵐ x ∂μ, HasRate (fun n => μ.real ((P n).cell x)) p)
    (hq : ∀ᵐ x ∂μ, HasRate (fun n => (P n).mass a μ x) p)
    (hd : ∀ᵐ x ∂μ, HasRate (fun n => μ.real ((D n).cell x)) d) :
    ∀ᵐ x ∂μ, HasRate (fun n => (D n).mass a μ x) d := by
  let t := fun _ : X => ()
  have ht : Measurable t := measurable_const
  have htA : MeasurableSpace.comap t inferInstance ≤ mY.comap a := by
    rw [show MeasurableSpace.comap t inferInstance = ⊥ from MeasurableSpace.comap_const ()]
    exact bot_le
  have h₁ := ae_likelihood (μ := μ) (I := fun n => (D n).I) (p := fun n => (D n).read)
    (fun n i => (D n).meas (measurableSet_singleton i)) (fun _ => htA) (fun _ => ha.comap_le)
  have h₂ := ae_likelihood (μ := μ) (I := fun n => (P n).I) (p := fun n => (P n).read)
    (fun n i => (P n).meas (measurableSet_singleton i))
    (A := fun n => (D n).info t) (B := fun n => (D n).info a)
    (fun n => by rw [Block.info_eq, Block.info_eq]; exact sup_le_sup htA le_rfl)
    (fun n => (Block.together_meas a ha _).comap_le)
  filter_upwards [hp, hq, hd, h₁, h₂,
    ae_all_iff.mpr fun n => Block.chain (μ := μ) ht (D n) (P n),
    ae_all_iff.mpr fun n => Block.chain (μ := μ) ha (D n) (P n)]
      with x hx hy hz h₁x h₂x htx hax
  have htμ : law μ t x = μ := trivial_law μ x
  refine condition_sandwich hx hy hz ?_ ?_
  · filter_upwards [h₁x] with n hn
    change (law μ t x).real ((D n).cell x) ≤ _ at hn
    rwa [htμ] at hn
  filter_upwards [h₂x] with n hn
  have e := htx n
  have f := hax n
  rw [Block.mass_of_coarser (hDP n)] at e f
  let C := ((n : ℝ) + 1)^2
  let v := (condExpKernel μ ((D n).info t) x).real ((P n).cell x)
  let w := (condExpKernel μ ((D n).info a) x).real ((P n).cell x)
  have e' : μ.real ((P n).cell x) = μ.real ((D n).cell x) * v := by
    simpa only [Block.mass, htμ] using e
  calc
    _ = μ.real ((D n).cell x) * v * (D n).mass a μ x := by rw [e']
    _ ≤ μ.real ((D n).cell x) * (C * w) * (D n).mass a μ x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn measureReal_nonneg)
        measureReal_nonneg
    _ = C * (P n).mass a μ x * μ.real ((D n).cell x) := by rw [f]; unfold w; ring

end InvariantGraphs.TwoSided

namespace LedrappierYoung

variable {X I J : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace I] [Fintype I] [StandardBorelSpace I]
    [MeasurableSpace J] [Fintype J] [StandardBorelSpace J]
    {T : X ≃ X} {p : X → I} {q : X → J} {μ : Measure X} [IsProbabilityMeasure μ]

/-- Crossed observations. The forward word of p can be conditioned on
the entire backward name of q, with both names including time zero. -/
theorem crossWord_rates (ht : Ergodic T μ) (hi : Measurable T.symm)
    (hp : Measurable p) (hq : Measurable q) :
    ∀ᵐ x ∂μ, HasRate (fun n => (centeredWord ht.measurable hp n).mass (past T q) μ x)
      (-pastEntropy μ ht.measurable hp) ∧
      HasRate (fun n => μ.real ((centeredWord ht.measurable hp n).cell x))
        (-pastEntropy μ ht.measurable hp) := by
  let w := fun x => (p x, q x)
  have hw : Measurable w := hp.prodMk hq
  have hc (n : ℕ) : (centeredWord ht.measurable hp n).Coarser
      (centeredWord ht.measurable hw n) := by
    intro x y h
    exact funext fun j => congrArg Prod.fst (congrFun h j)
  have hle : pastAlg T q ≤ pastAlg T w := by
    have hm : Measurable[pastAlg T w] (past T w) := measurable_iff_comap_le.mpr le_rfl
    let _ : MeasurableSpace X := pastAlg T w
    exact (measurable_pi_iff.mpr fun j : ℕ =>
      ((measurable_pi_apply j).comp hm).snd).comap_le
  have hj := centeredWord_rates ht hi hw
  have hd := (centeredWord_rates ht hi hp).mono fun _ h => h.2
  have h₁ := hj.mono fun _ h => h.1
  have h₂ := hj.mono fun _ h => h.2
  have ha := measurable_past hi hw
  have hfull := InvariantGraphs.TwoSided.condition ha hc h₂ h₁ hd
  exact (InvariantGraphs.TwoSided.forget ha hc h₂ h₁ hfull
    (B := fun _ => pastAlg T q) (fun _ => hle)).and hd

end LedrappierYoung
