module

public import PesinBridge.Conditioning
public import PesinBridge.FiniteNames
public import PesinBridge.FiniteShannon
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Conditional information as a supremum of finite entropies

Coding an observation by finitely many bits enlarges each fiber, hence
reduces the information at every point of positive conditional mass.
A separating sequence of such names recovers the original mass in the
limit. Integrable information permits passage to expectations.
-/

@[expose] public section

open MeasureTheory MeasurableSpace Filter Set
open scoped Topology
open SmoothDynamics.ConditionalPlaques

namespace InvariantGraphs

variable {X Y C : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace C] [StandardBorelSpace C]
    {μ : Measure X} [IsProbabilityMeasure μ] {a : X → Y} {c : X → C}

omit [StandardBorelSpace Y] [StandardBorelSpace C] [MeasurableSpace C] in
private theorem norm_information_comp_le {ι : Type*} (e : C → ι) (x : X)
    (hx : 0 < (weight μ a c x).toReal) :
    ‖-Real.log ((law μ a x).real {y | e (c y) = e (c x)})‖ ≤
      -Real.log (weight μ a c x).toReal := by
  rw [Real.norm_of_nonneg (neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg measureReal_le_one))]
  exact neg_le_neg (Real.log_le_log hx (measureReal_mono (fun _ hy => congrArg e hy)))

omit [StandardBorelSpace C] in
/-- Every measurable finite coding has conditional entropy bounded by
the original conditional information. -/
theorem finite_shannon_le {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {e : C → ι} (ha : Measurable a) (hc : Measurable c)
    (he : Measurable e) (hpos : ∀ᵐ x ∂μ, 0 < (weight μ a c x).toReal)
    (hint : Integrable (fun x => -Real.log (weight μ a c x).toReal) μ) :
    (∫ x, (∑ i, Real.negMulLog ((law μ a x).real {y | e (c y) = i})) ∂μ) ≤
      ∫ x, -Real.log (weight μ a c x).toReal ∂μ := by
  refine (finite_shannon μ ha (he.comp hc)).symm.trans_le ?_
  apply integral_mono_ae (finite_shannon_integrable μ ha (he.comp hc)) hint
  filter_upwards [hpos] with x hx
  exact (le_abs_self _).trans (norm_information_comp_le e x hx)

omit [StandardBorelSpace C] in
/-- A separating sequence of nested finite names realizes the supremum
in the limit. -/
theorem tendsto_finite_shannon {e : ∀ n : ℕ, C → (Fin n → Bool)}
    (he : ∀ n, Measurable (e n))
    (hsep : ∀ z : C, Antitone (fun n => {w | e n w = e n z}) ∧
      (⋂ n, {w | e n w = e n z}) = {z})
    (ha : Measurable a) (hc : Measurable c)
    (hpos : ∀ᵐ x ∂μ, 0 < (weight μ a c x).toReal)
    (hint : Integrable (fun x => -Real.log (weight μ a c x).toReal) μ) :
    Tendsto (fun n => ∫ x, (∑ i, Real.negMulLog ((law μ a x).real {y | e n (c y) = i})) ∂μ)
      atTop (𝓝 (∫ x, -Real.log (weight μ a c x).toReal ∂μ)) := by
  let I (n : ℕ) (x : X) := -Real.log ((law μ a x).real {y | e n (c y) = e n (c x)})
  have hlim : Tendsto (fun n => ∫ x, I n x ∂μ) atTop
      (𝓝 (∫ x, -Real.log (weight μ a c x).toReal ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (finite_shannon_integrable μ ha ((he n).comp hc)).1) hint
      (fun n => hpos.mono (norm_information_comp_le (e n))) ?_
    filter_upwards [hpos] with x hx
    exact ((tendsto_finite_name_mass he hsep hc (law μ a x) x).log hx.ne').neg
  exact hlim.congr' (Eventually.of_forall fun n => finite_shannon μ ha ((he n).comp hc))

/-- The expected information of a standard Borel observation is the
least upper bound of all its finite binary conditional entropies. -/
theorem shannon_lub (ha : Measurable a) (hc : Measurable c)
    (hpos : ∀ᵐ x ∂μ, 0 < (weight μ a c x).toReal)
    (hint : Integrable (fun x => -Real.log (weight μ a c x).toReal) μ) :
    IsLUB {s : ℝ | ∃ (n : ℕ) (e : C → (Fin n → Bool)), Measurable e ∧
      s = ∫ x, (∑ i, Real.negMulLog ((law μ a x).real {y | e (c y) = i})) ∂μ}
      (∫ x, -Real.log (weight μ a c x).toReal ∂μ) := by
  constructor
  · rintro _ ⟨_, _, he, rfl⟩
    exact finite_shannon_le ha hc he hpos hint
  · intro b hb
    obtain ⟨e, he, hsep⟩ := exists_finite_names C
    exact le_of_tendsto' (tendsto_finite_shannon he hsep ha hc hpos hint)
      fun n => hb ⟨n, e n, he n, rfl⟩

/-- Equivalently one can take all finite alphabets `Fin n`. -/
theorem shannon_lub_fin (ha : Measurable a) (hc : Measurable c)
    (hpos : ∀ᵐ x ∂μ, 0 < (weight μ a c x).toReal)
    (hint : Integrable (fun x => -Real.log (weight μ a c x).toReal) μ) :
    IsLUB {s : ℝ | ∃ (n : ℕ) (e : C → Fin n), Measurable e ∧
      s = ∫ x, (∑ i, Real.negMulLog ((law μ a x).real {y | e (c y) = i})) ∂μ}
      (∫ x, -Real.log (weight μ a c x).toReal ∂μ) := by
  constructor
  · rintro _ ⟨_, _, he, rfl⟩
    exact finite_shannon_le ha hc he hpos hint
  · intro b hb
    apply (shannon_lub ha hc hpos hint).2
    rintro _ ⟨n, e, he, rfl⟩
    let j := Fintype.equivFin (Fin n → Bool)
    apply hb
    refine ⟨_, j ∘ e, Measurable.of_discrete.comp he, ?_⟩
    apply integral_congr_ae
    refine ae_of_all _ fun x => Fintype.sum_equiv j _ _ ?_
    intro i
    simp only [Function.comp_apply, EmbeddingLike.apply_eq_iff_eq]

end InvariantGraphs
