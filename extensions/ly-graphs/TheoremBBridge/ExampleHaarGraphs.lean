import TheoremBBridge.ExampleHaar
import TheoremBBridge.ExampleGlobal
import Mathlib.MeasureTheory.Measure.Support

/-!
# Canonical ergodic probabilities on the two smooth graph examples

For each of the two skew products, the continuous invariant section
transports the same Haar probability to a totally ergodic probability.
The support is exactly the full invariant graph and the projection to
the cat base recovers the original Haar probability.
-/

open Set MeasureTheory Manifold
open scoped Manifold ContDiff
open InvariantGraphs.ExampleProjective InvariantGraphs.ExampleCat

namespace LedrappierYoung.CatModel
noncomputable section

scoped instance : MeasurableSpace Plane := borel Plane
scoped instance : BorelSpace Plane := ⟨rfl⟩

variable {a b c : ℝ} {F : X × Plane ≃ₜ X × Plane} {g : X → X × Plane}

structure HaarGraph (F : X × Plane ≃ₜ X × Plane) (g : X → X × Plane) : Prop where
  probability : IsProbabilityMeasure (haar.map g)
  projects : MeasurePreserving Prod.fst (haar.map g) haar
  support : (haar.map g).support = range g
  ergodic : Ergodic F (haar.map g)
  iterates : ∀ n : ℕ, 0 < n → Ergodic F^[n] (haar.map g)

theorem haar_graph (h : GraphProperties F g a b c) : HaarGraph F g := by
  have hg : MeasurePreserving g haar (haar.map g) := ⟨h.continuous.measurable,rfl⟩
  have hF : Measurable F := F.continuous.measurable
  have hc : Function.Semiconj g T F := fun x => (h.invariant x).symm
  refine ⟨(Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).mpr inferInstance,
    ⟨measurable_fst,?_⟩,?_,hg.ergodic_of_ergodic_semiconj ergodic_T hF hc,
    fun n hn => hg.ergodic_of_ergodic_semiconj (ergodic_T_iterate hn)
      (hF.iterate n) (hc.iterate_right n)⟩
  · rw [Measure.map_map measurable_fst hg.measurable,
      show Prod.fst ∘ g = id from funext h.right_inverse, Measure.map_id]
  · rw [Measure.support_eq_forall_isOpen]
    ext z
    constructor
    · intro hz
      by_contra hn
      have ho := (isCompact_range h.continuous).isClosed.isOpen_compl
      have hp := hz (range g)ᶜ hn ho
      rw [Measure.map_apply hg.measurable ho.measurableSet] at hp
      simp at hp
    · rintro ⟨x,rfl⟩ U hx hU
      rw [Measure.map_apply hg.measurable hU.measurableSet]
      exact (hU.preimage h.continuous).measure_pos haar ⟨x,hx⟩

/-- Both smooth examples have ergodic graph probabilities with the same marginal. -/
theorem haar_skew (ha : 1 < a) (hab : a < b) (hb : b < lam) (i : Bool) :
    HaarGraph (skewDiffeomorphism ha (ha.trans hab) i).toHomeomorph
      (sectionMap i (if i then b else a)) :=
  haar_graph (graph_properties ha hab hb i)

end
end LedrappierYoung.CatModel
