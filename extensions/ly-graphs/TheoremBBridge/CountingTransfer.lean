import TheoremBBridge.Rectangles

/-!
# A weighted counting lemma for overlapping observations

Take independent points with laws σ and τ. For each observation y, consider
the centers x which see y. If their total weight under σ is bounded by W x
at every such center, the τ-mass seen from a typical x, multiplied by the
weight there, is at most W x up to a summable exceptional probability.
The bound is uniform over measurable relations, including overlapping
families of sets. No covering theorem or bound on the alphabet size is used.
-/

open MeasureTheory ProbabilityTheory Filter Set
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open scoped ENNReal

namespace InvariantGraphs.TwoSided.Counting

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {σ : Measure X} [IsFiniteMeasure σ] {τ : Measure Y} [IsProbabilityMeasure τ]
    {R : X → Set Y} {w W : X → ℝ} {S : Set X}

private theorem reciprocal_bound {E : Set (X × Y)} (hE : MeasurableSet E)
    {g V : X → ℝ≥0∞} (hg : Measurable g) (hV : Measurable V)
    (h : ∀ x y, (x,y) ∈ E → (∫⁻ z in {z | (z,y) ∈ E}, g z ∂σ) ≤ V x) :
    (∫⁻ x, g x / V x * τ (Prod.mk x ⁻¹' E) ∂σ) ≤ 1 := by
  let f (x : X) (y : Y) := E.indicator (fun t => g t.1 / V t.1) (x,y)
  have hf : Measurable (Function.uncurry f) :=
    ((hg.div hV).comp measurable_fst).indicator hE
  have hx (x : X) : (∫⁻ y, f x y ∂τ) = g x / V x * τ (Prod.mk x ⁻¹' E) := by
    have he (y : Y) : f x y = (Prod.mk x ⁻¹' E).indicator (fun _ => g x / V x) y :=
      (indicator_comp_right (Prod.mk x) (g := fun t => g t.1 / V t.1)).symm
    simp_rw [he]
    rw [lintegral_indicator (measurable_prodMk_left hE), setLIntegral_const]
  have hy (y : Y) : (∫⁻ x, f x y ∂σ) ≤ 1 := by
    let D := {x | (x,y) ∈ E}
    let J := ∫⁻ z in D, g z ∂σ
    have he (x : X) : f x y = D.indicator (fun z => g z / V z) x :=
      (indicator_comp_right (fun z : X => (z,y)) (g := fun t => g t.1 / V t.1)).symm
    simp_rw [he]
    rw [lintegral_indicator (show MeasurableSet D from measurable_prodMk_right hE)]
    calc
      _ ≤ ∫⁻ z in D, g z * J⁻¹ ∂σ := by
        apply setLIntegral_mono (hg.mul measurable_const)
        intro z hz
        rw [div_eq_mul_inv]
        exact mul_le_mul_right (ENNReal.inv_le_inv.mpr (h _ _ hz)) _
      _ = J * J⁻¹ := lintegral_mul_const _ hg
      _ ≤ 1 := ENNReal.mul_inv_le_one J
  simp_rw [← hx]
  rw [lintegral_lintegral_swap hf.aemeasurable]
  simpa using (lintegral_mono (μ := τ) (g := fun _ => 1) hy)

/-- The exceptional probability is independent of the number of observations.
The hypothesis controls the total weight of the centers sharing an observation. -/
theorem weighted_comparison (hS : MeasurableSet S)
    (hR : MeasurableSet {t : X × Y | t.2 ∈ R t.1}) (hw : Measurable w)
    (hW : Measurable W) (hW₀ : ∀ x, 0 ≤ W x)
    (h : ∀ x ∈ S, ∀ y ∈ R x,
      (∫⁻ z in {z | z ∈ S ∧ y ∈ R z}, ENNReal.ofReal (w z) ∂σ) ≤ ENNReal.ofReal (W x))
    {C : ℝ} (hC : 0 < C) :
    σ.real {x | x ∈ S ∧ C * W x < w x * τ.real (R x)} ≤ 1 / C := by
  let E := {t : X × Y | t.1 ∈ S ∧ t.2 ∈ R t.1}
  have hE : MeasurableSet E := (measurable_fst hS).inter hR
  let f (x : X) := ENNReal.ofReal (w x) / ENNReal.ofReal (W x) * τ (Prod.mk x ⁻¹' E)
  have hf : Measurable f := (hw.ennreal_ofReal.div hW.ennreal_ofReal).mul
    (measurable_measure_prodMk_left hE)
  have hI : (∫⁻ x, f x ∂σ) ≤ 1 :=
    reciprocal_bound hE hw.ennreal_ofReal hW.ennreal_ofReal (fun x y hxy => h x hxy.1 y hxy.2)
  have hsub : {x | x ∈ S ∧ C * W x < w x * τ.real (R x)} ⊆
      {x | ENNReal.ofReal C ≤ f x} := by
    rintro x ⟨hx, he⟩
    have hp : 0 < w x * τ.real (R x) := (mul_nonneg hC.le (hW₀ x)).trans_lt he
    have hw' := (pos_of_mul_pos_left hp measureReal_nonneg).le
    have e : Prod.mk x ⁻¹' E = R x := by ext y; exact and_iff_right hx
    change ENNReal.ofReal C ≤ f x
    unfold f
    rw [e, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
    apply le_of_lt
    apply (ENNReal.lt_div_iff_mul_lt (.inr ENNReal.ofReal_ne_top)
      (.inl ENNReal.ofReal_ne_top)).mpr
    have he' := (ENNReal.ofReal_lt_ofReal_iff hp).mpr he
    rwa [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul hw', measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at he'
  have hm := (mul_meas_ge_le_lintegral hf (ENNReal.ofReal C) (μ := σ)).trans hI
  have hm' := ENNReal.toReal_mono ENNReal.one_ne_top hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, ENNReal.toReal_one] at hm'
  exact (measureReal_mono hsub).trans ((le_div_iff₀' hC).mpr hm')

noncomputable def loss (n : ℕ) : ℝ := ((n : ℝ) + 1)^2

theorem loss_pos (n : ℕ) : 0 < loss n := by unfold loss; positivity

theorem loss_rate : SmoothDynamics.GrowthTransport.HasRate loss 0 :=
  LedrappierYoung.polynomial_loss_rate

/-- Borel–Cantelli applied to the weighted comparison. The observation may
change at every time and the geometric bound is required only eventually. -/
theorem ae_weighted {R : ℕ → X → Set Y} {w W : ℕ → X → ℝ}
    (hS : MeasurableSet S)
    (hR : ∀ n, MeasurableSet {t : X × Y | t.2 ∈ R n t.1}) (hw : ∀ n, Measurable (w n))
    (hW : ∀ n, Measurable (W n)) (hW₀ : ∀ n x, 0 ≤ W n x)
    (h : ∀ᶠ n in atTop, ∀ x ∈ S, ∀ y ∈ R n x,
      (∫⁻ z in {z | z ∈ S ∧ y ∈ R n z}, ENNReal.ofReal (w n z) ∂σ) ≤ ENNReal.ofReal (W n x)) :
    ∀ᵐ x ∂σ, x ∈ S → ∀ᶠ n in atTop, w n x * τ.real (R n x) ≤ loss n * W n x := by
  let bad (n : ℕ) := {x | x ∈ S ∧ loss n * W n x < w n x * τ.real (R n x)}
  have hs : Summable (fun n : ℕ => 1 / loss n) := by
    simpa only [Nat.cast_add, Nat.cast_one, loss] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have ht : Summable (fun n => σ.real (bad n)) := by
    apply hs.of_norm_bounded_eventually_nat
    filter_upwards [h] with n hn
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact weighted_comparison hS (hR n) (hw n) (hW n) (hW₀ n) hn (loss_pos n)
  have hsum : (∑' n, σ (bad n)) ≠ ∞ := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ht.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with x hx
  exact fun hxS => hx.mono fun _ hn => le_of_not_gt fun he => hn ⟨hxS, he⟩

end InvariantGraphs.TwoSided.Counting
