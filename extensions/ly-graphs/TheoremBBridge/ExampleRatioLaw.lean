import TheoremBBridge.ExampleRatioLawMass
import SmoothDynamics.ConditionalTower
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Comparing conditional masses by summing over atoms

On each fiber of the second observation, intersect with the current
exceptional set. The first observation is constant on this intersection,
so the two conditional measures are fixed while the centers vary.
The exceptional mass estimate of `ratio_mass_le` therefore applies.
Integrating it and using Borel–Cantelli gives the comparison eventually
at almost every point.

No positivity assumption on the atoms of the second conditional measure
is needed. Strict failure already forces positive mass for the first
conditional measure. The comparison uses the stated radius, with no
loss from enlarging balls.
-/

open MeasureTheory ProbabilityTheory Filter Set
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open scoped ENNReal

namespace LedrappierYoung.CatModel

noncomputable section

variable {X Y B Z : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [MeasurableEq Y] [MeasurableSpace B] [MeasurableEq B]
    [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ]

omit [MeasurableEq Y] in
private theorem measurable_law_test {a : X → Y} (ha : Measurable a) {T : X → Set X}
    (hT : MeasurableSet {q : X × X | q.2 ∈ T q.1}) :
    Measurable fun x => (law μ a x).real (T x) := by
  let κ : Kernel X X :=
    (condExpKernel μ (MeasurableSpace.comap a inferInstance)).comap id (measurable_id'' ha.comap_le)
  exact (Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) hT
    (fun _ => inferInstance)).ennreal_toReal

/-- The mass of the exceptional centers is bounded by the comparison
factor. The hypotheses on the tests and the observations are needed
only at these centers. -/
theorem ratio_bad_measure {a : X → Y} {b : X → B} {p : X → Y}
    {T : X → Set X} {D : Set X} {c : ℝ} (hb : Measurable b) (hp : Measurable p)
    (hD : MeasurableSet D) (hc : 0 < c)
    (hgeom : ∀ x ∈ D, ∀ y ∈ D, b y = b x → a y = a x ∧
      ∀ z, p z = p y → z ∈ T x)
    (hbad : ∀ x ∈ D, (law μ a x).real (T x) * (law μ b x).real {z | p z = p x} <
      c * (law μ a x).real {z | p z = p x}) :
    μ D ≤ ENNReal.ofReal c := by
  have htotal : μ D = ∫⁻ x, law μ b x D ∂μ := by
    calc
      μ D = (condExpKernel μ _ ∘ₘ μ.trim hb.comap_le) D := by
        rw [condExpKernel_comp_trim]
      _ = ∫⁻ x, law μ b x D ∂μ := by
        rw [Measure.bind_apply hD (condExpKernel μ _).aemeasurable,
          lintegral_trim hb.comap_le (measurable_condExpKernel hD)]
  rw [htotal]
  apply lintegral_le_const
  filter_upwards [ae_same_label (μ := μ) hb] with x hx
  let E := D ∩ {y | b y = b x}
  have he : D =ᵐ[law μ b x] E := by
    filter_upwards [hx] with y hy
    exact (and_iff_left hy).symm
  rw [measure_congr he]
  rcases E.eq_empty_or_nonempty with he | ⟨x₀,hx₀⟩
  · rw [he,measure_empty]
    exact bot_le
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  apply ratio_mass_le (τ := law μ a x₀) (T := T) hc hp
  · intro y hy z hz
    exact (hgeom y hy.1 z hz.1 (hz.2.trans hy.2.symm)).2
  intro y hy
  have ha := (hgeom x₀ hx₀.1 y hy.1 (hy.2.trans hx₀.2.symm)).1
  have hu := hbad y hy.1
  rwa [law_eq_of_label_eq (μ := μ) ha,
    law_eq_of_label_eq (μ := μ) (show b y = b x from hy.2)] at hu

variable {φ : X → Z} {a : X → Y} {b : ℕ → X → B} {p : ℕ → X → Y}
    {G : ℕ → Set X} {ρ : ℕ → ℝ} {ε : ℝ}

/-- A summable sequence of losses suffices for an eventual comparison.
The admissible centers and measurable tests may vary at every scale. -/
theorem ratio_law_summable {T : ℕ → X → Set X} {w : ℕ → ℝ}
    (hT : ∀ n, MeasurableSet {q : X × X | q.2 ∈ T n q.1})
    (ha : Measurable a) (hb : ∀ n, Measurable (b n)) (hp : ∀ n, Measurable (p n))
    (hG : ∀ n, MeasurableSet (G n)) (hw : ∀ n, 0 < w n) (hs : Summable w)
    (hev : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, x ∈ G n)
    (hgeom : ∀ n, ∀ x ∈ G n, ∀ y ∈ G n, b n y = b n x →
      a y = a x ∧ ∀ z, p n z = p n y → z ∈ T n x) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      w n * (law μ a x).real {z | p n z = p n x} ≤
        (law μ a x).real (T n x) * (law μ (b n) x).real {z | p n z = p n x} := by
  let F := fun n x => {z | p n z = p n x}
  let D := fun n => G n ∩ {x |
    (law μ a x).real (T n x) * (law μ (b n) x).real (F n x) <
      w n * (law μ a x).real (F n x)}
  have hD (n : ℕ) : MeasurableSet (D n) := by
    have hF : MeasurableSet {q : X × X | q.2 ∈ F n q.1} :=
      measurableSet_eq_fun ((hp n).comp measurable_snd) ((hp n).comp measurable_fst)
    exact (hG n).inter (measurableSet_lt
      ((measurable_law_test μ ha (T := T n) (hT n)).mul
        (measurable_law_test μ (hb n) (T := F n) hF))
      (measurable_const.mul (measurable_law_test μ ha (T := F n) hF)))
  have hbound (n : ℕ) : μ (D n) ≤ ENNReal.ofReal (w n) :=
    ratio_bad_measure μ (a := a) (T := T n) (hb n) (hp n) (hD n) (hw n)
      (fun x hx y hy => hgeom n x hx.1 y hy.1) (fun _ hx => hx.2)
  have hsum : (∑' n, μ (D n)) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum hbound)
  filter_upwards [hev,ae_eventually_notMem hsum] with x hx hd
  filter_upwards [hx,hd] with n hg hn
  exact le_of_not_gt fun h => hn ⟨hg,h⟩

/-- Exponential comparison for the preimages of closed balls. -/
theorem ratio_law_of_eventually_mem
    (hφ : Measurable φ) (ha : Measurable a) (hb : ∀ n, Measurable (b n))
    (hp : ∀ n, Measurable (p n)) (hG : ∀ n, MeasurableSet (G n))
    (hε : 0 < ε) (hev : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, x ∈ G n)
    (hgeom : ∀ n, ∀ x ∈ G n, ∀ y ∈ G n, b n y = b n x →
      a y = a x ∧ ∀ z, p n z = p n y → dist (φ z) (φ x) ≤ ρ n) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      Real.exp (-ε * n) * (law μ a x).real {z | p n z = p n x} ≤
        (law μ a x).real (φ ⁻¹' Metric.closedBall (φ x) (ρ n)) *
          (law μ (b n) x).real {z | p n z = p n x} := by
  refine ratio_law_summable μ (T := fun n x => φ ⁻¹' Metric.closedBall (φ x) (ρ n))
    (w := fun n => Real.exp (-ε * n)) ?_ ha hb hp hG (fun _ => Real.exp_pos _)
    (Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos hε) (fun _ => le_rfl)) hev hgeom
  intro n
  exact measurableSet_le ((hφ.comp measurable_snd).dist (hφ.comp measurable_fst)) measurable_const

/-- Version for ratios with eventually positive denominators. -/
theorem ratio_law
    (hφ : Measurable φ) (ha : Measurable a) (hb : ∀ n, Measurable (b n))
    (hp : ∀ n, Measurable (p n)) (hG : ∀ n, MeasurableSet (G n)) (hε : 0 < ε)
    (hev : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, x ∈ G n ∧
      0 < (law μ (b n) x).real {z | p n z = p n x})
    (hgeom : ∀ n, ∀ x ∈ G n, ∀ y ∈ G n, b n y = b n x →
      a y = a x ∧ ∀ z, p n z = p n y → dist (φ z) (φ x) ≤ ρ n) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      Real.exp (-ε * n) * (law μ a x).real {z | p n z = p n x} ≤
        (law μ a x).real (φ ⁻¹' Metric.closedBall (φ x) (ρ n)) *
          (law μ (b n) x).real {z | p n z = p n x} :=
  ratio_law_of_eventually_mem μ hφ ha hb hp hG hε
    (hev.mono fun _ hx => hx.mono fun _ hn => hn.1) hgeom

end
end LedrappierYoung.CatModel
