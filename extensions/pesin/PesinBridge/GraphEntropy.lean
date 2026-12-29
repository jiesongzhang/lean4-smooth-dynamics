module

public import PesinBridge.EntropyRigidity
public import SmoothDynamics.ConditionalTransport

/-!
# Conditional probabilities and entropy on the graph of a section

The graph measure is the pushforward by a measurable section. Labeling
its points by the projection transports the conditional laws in both
directions. The factor relation then identifies all cylinder masses,
including the one-step information used to define the entropy.
-/

@[expose] public section

open MeasureTheory MeasurableSpace Filter Set
open SmoothDynamics.ConditionalCylinder SmoothDynamics.ConditionalPlaques
open SmoothDynamics.ConditionalTransport

namespace InvariantGraphs

variable {M N B : Type*} [mB : MeasurableSpace B] {b : M → B}
    {f : M ≃ M} {F : N ≃ N} {proj : N → M} {φ : M → N}

/-- Pullback along a factor preserves the increasing property. -/
theorem graph_increasing (hfac : Function.Semiconj proj F f)
    (hib : mB.comap b ≤ (mB.comap b).comap f) :
    mB.comap (b ∘ proj) ≤ (mB.comap (b ∘ proj)).comap F := by
  simpa only [comap_comp, Function.comp_assoc, hfac.comp_eq] using
    comap_mono (g := proj) hib

variable [MeasurableSpace M] [MeasurableSpace N] [StandardBorelSpace N] {μ : Measure M}

omit mB in
/-- Future labels distinguish points on the graph above the conull
set of base points where the base labels distinguish points. -/
theorem graph_nameGenerates (hp : Measurable proj) (hm : Measurable φ)
    (hid : Function.LeftInverse proj φ) (hfac : Function.Semiconj proj F f)
    (hgen : NameGenerates μ f b) : NameGenerates (μ.map φ) F (b ∘ proj) := by
  obtain ⟨Z, hZ, hz, hi⟩ := hgen
  let S := (proj ⁻¹' Z) ∩ {z | φ (proj z) = z}
  have hS : MeasurableSet S := (hp hZ).inter (measurableSet_eq_fun (hm.comp hp) measurable_id)
  refine ⟨S, hS, (ae_map_iff hm.aemeasurable hS).mpr ?_, ?_⟩
  · filter_upwards [hz] with x hx
    exact ⟨(show proj (φ x) ∈ Z by rwa [hid x]), congrArg φ (hid x)⟩
  · intro x hx y hy he
    have hxy : proj x = proj y := by
      apply hi hx.1 hy.1
      funext n
      simpa only [Function.comp_apply, hfac.iterate_right n x, hfac.iterate_right n y] using congrFun he n
    exact hx.2.symm.trans ((congrArg φ hxy).trans hy.2)

variable [StandardBorelSpace M] [IsProbabilityMeasure μ]

/-- At almost every base point the conditional probability on the graph
is the pushforward by the section. No inverse on the ambient space is needed. -/
theorem graph_ae_lifted_law (hb : Measurable b) (hp : Measurable proj) (hm : Measurable φ)
    (hid : Function.LeftInverse proj φ) :
    ∀ᵐ x ∂μ, (law μ b x).map φ = law (μ.map φ) (b ∘ proj) (φ x) := by
  have hφ : MeasurePreserving φ μ (μ.map φ) := ⟨hm, rfl⟩
  simpa only [Function.comp_assoc, hid.id, Function.comp_id] using ae_map_law hφ (hb.comp hp)

/-- Projecting the graph conditionals recovers the base conditional law,
with one exceptional set valid for all tests. -/
theorem graph_ae_law (hb : Measurable b) (hp : Measurable proj) (hm : Measurable φ)
    (hid : Function.LeftInverse proj φ) :
    ∀ᵐ x ∂μ, (law (μ.map φ) (b ∘ proj) (φ x)).map proj = law μ b x := by
  filter_upwards [graph_ae_lifted_law (μ := μ) hb hp hm hid] with x hx
  rw [← hx, Measure.map_map hp hm, hid.id, Measure.map_id]

variable [MeasurableSingletonClass B]

/-- Cylinder masses agree for every time on a common conull set. -/
theorem graph_ae_mass (hb : Measurable b) (hp : Measurable proj) (hm : Measurable φ)
    (hid : Function.LeftInverse proj φ) (hf : Measurable f)
    (hfac : Function.Semiconj proj F f) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, mass μ f b x n = mass (μ.map φ) F (b ∘ proj) (φ x) n := by
  filter_upwards [graph_ae_law (μ := μ) hb hp hm hid] with x hx n
  have hpre : proj ⁻¹' atom f b x n = atom F (b ∘ proj) (φ x) n := by
    ext y
    simp only [mem_preimage, atom, mem_ofPred_eq, Function.comp_apply,
      hfac.iterate_right n y, hfac.iterate_right n (φ x), hid x]
  unfold mass Measure.real
  rw [← hx, Measure.map_apply hp (measurableSet_atom hf hb x n), hpre]

variable [IsProbabilityMeasure (μ.map φ)]

/-- The conditional one-step information has the same expectation on
the base and on the graph. -/
theorem graph_stepRate (hb : Measurable b) (hp : Measurable proj) (hm : Measurable φ)
    (hid : Function.LeftInverse proj φ) (hf : Measurable f)
    (hfac : Function.Semiconj proj F f) :
    stepRate μ f b = stepRate (μ.map φ) F (b ∘ proj) := by
  unfold stepRate
  rw [(hm.measurableEmbedding hid.injective).integral_map]
  apply integral_congr_ae
  filter_upwards [graph_ae_mass (μ := μ) hb hp hm hid hf hfac] with x hx
  rw [hx 1]

/-- Positivity and integrability transfer in both directions. -/
theorem graph_finiteStep_iff (hb : Measurable b) (hp : Measurable proj) (hm : Measurable φ)
    (hid : Function.LeftInverse proj φ) (hf : Measurable f)
    (hfac : Function.Semiconj proj F f) :
    FiniteStep μ f b ↔ FiniteStep (μ.map φ) F (b ∘ proj) := by
  have he := hm.measurableEmbedding hid.injective
  have hmass := graph_ae_mass (μ := μ) hb hp hm hid hf hfac
  unfold FiniteStep
  rw [he.ae_map_iff, he.integrable_map_iff]
  refine and_congr (eventually_congr ?_) (integrable_congr ?_)
  · filter_upwards [hmass] with x hx
    rw [hx 1]
  · filter_upwards [hmass] with x hx using congrArg (fun r => -Real.log r) (hx 1)

end InvariantGraphs
