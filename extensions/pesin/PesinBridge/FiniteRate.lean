module

public import PesinBridge.EntropyRigidity
public import PesinBridge.ShannonLimit
import SmoothDynamics.InfoLimit

/-!
# A finite-alphabet criterion for one-step information

Uniform boundedness of the conditional entropies of all finite codings
forces positive conditional mass of the full next label almost surely.
It also gives integrability of its information. In this case the supremum
of the finite entropies is exactly the one-step rate.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology
open SmoothDynamics.ConditionalCylinder SmoothDynamics.ConditionalPlaques

namespace InvariantGraphs

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {a : X → Y} {f : X ≃ X}

/-- Conditional entropies of finite codings of the next label, given the
full present label. -/
def finiteRates (μ : Measure X) [IsProbabilityMeasure μ] (f : X ≃ X) (a : X → Y) : Set ℝ :=
  {s | ∃ (n : ℕ) (e : Y → Fin n), Measurable e ∧
    s = ∫ x, (∑ i, Real.negMulLog ((law μ a x).real {y | e (a (f y)) = i})) ∂μ}

/-- All finite conditional entropies are bounded by the step rate, and
no smaller number bounds them. -/
theorem FiniteStep.isLUB (h : FiniteStep μ f a) (hf : Measurable f) (ha : Measurable a) :
    IsLUB (finiteRates μ f a) (stepRate μ f a) :=
  shannon_lub_fin ha (ha.comp hf) h.1 h.2

omit [StandardBorelSpace Y] in
/-- Each observed symbol in a countable alphabet has positive conditional
mass at almost every point where it is observed. -/
theorem ae_positive_countable_fiber {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {c : X → ι} (ha : Measurable a) (hc : Measurable c) :
    ∀ᵐ x ∂μ, 0 < (law μ a x).real {y | c y = c x} := by
  have h : ∀ᵐ x ∂μ, ∀ i : ι, c x = i → 0 < law μ a x {y | c y = i} :=
    ae_all_iff.mpr fun i => ae_pos_on_set ha.comap_le (hc (measurableSet_singleton i))
  filter_upwards [h] with x hx
  exact ENNReal.toReal_pos (hx (c x) rfl).ne' (measure_ne_top _ _)

/-- Finite one-step information is equivalent to uniform boundedness of
the finite conditional entropies. No assumption on the positivity of the
full conditional mass is needed for the converse. -/
theorem finiteStep_iff_bddAbove (hf : Measurable f) (ha : Measurable a) :
    FiniteStep μ f a ↔ BddAbove (finiteRates μ f a) := by
  refine ⟨fun h => ⟨_, (h.isLUB hf ha).1⟩, fun hb => ?_⟩
  obtain ⟨e, he, hsep⟩ := exists_finite_names Y
  let c := a ∘ f
  have hc : Measurable c := ha.comp hf
  let p (n : ℕ) (x : X) := (law μ a x).real {y | e n (c y) = e n (c x)}
  let H (n : ℕ) := ∫ x, -Real.log (p n x) ∂μ
  have hsub : range H ⊆ finiteRates μ f a := by
    rintro _ ⟨n, rfl⟩
    let j := Fintype.equivFin (Fin n → Bool)
    refine ⟨_, j ∘ e n, Measurable.of_discrete.comp (he n), ?_⟩
    have hm : Measurable ((j ∘ e n) ∘ c) := (Measurable.of_discrete.comp (he n)).comp hc
    refine Eq.trans ?_ (finite_shannon μ ha hm)
    simp only [H, p, c, Function.comp_apply, EmbeddingLike.apply_eq_iff_eq]
  have hpos : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < p n x ∧ p n x ≤ 1 := by
    refine ae_all_iff.mpr fun n => ?_
    filter_upwards [ae_positive_countable_fiber (μ := μ) ha ((he n).comp hc)] with x hx
    exact ⟨hx, measureReal_le_one⟩
  have hanti : ∀ᵐ x ∂μ, Antitone (fun n => p n x) := by
    refine ae_of_all _ fun x i j hij => measureReal_mono ?_
    exact preimage_mono ((hsep (c x)).1 hij)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => p n x) atTop (𝓝 (mass μ f a x 1)) :=
    ae_of_all _ fun x => tendsto_finite_name_mass he hsep hc (law μ a x) x
  have hi (n : ℕ) : Integrable (fun x => Real.log (p n x)) μ := by
    simpa only [p, c, Function.comp_apply, Pi.neg_def, neg_neg] using
      (finite_shannon_integrable μ ha ((he n).comp hc)).neg
  have hlub := isLUB_csSup (range_nonempty H) (hb.mono hsub)
  obtain ⟨hp, hint, _⟩ := SmoothDynamics.InfoLimit.infoLimit hpos hanti ht hi hlub
  exact ⟨hp, hint.neg⟩

/-- A common numerical upper bound on the finite conditional entropies
is equivalent to finite one-step information bounded by the same number. -/
theorem upperBound_finiteRates_iff (hf : Measurable f) (ha : Measurable a) {r : ℝ} :
    r ∈ upperBounds (finiteRates μ f a) ↔ FiniteStep μ f a ∧ stepRate μ f a ≤ r := by
  constructor
  · intro hr
    have h := (finiteStep_iff_bddAbove hf ha).mpr (show BddAbove (finiteRates μ f a) from ⟨r, hr⟩)
    exact ⟨h, (h.isLUB hf ha).2 hr⟩
  · rintro ⟨h, hr⟩ s hs
    exact ((h.isLUB hf ha).1 hs).trans hr

end InvariantGraphs
