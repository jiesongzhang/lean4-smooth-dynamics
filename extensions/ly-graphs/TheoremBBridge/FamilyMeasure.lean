import TheoremBBridge.FamilyHaar
import TheoremBBridge.FamilyBox
import TheoremBBridge.ExampleFrostman

/-!
# Full support, total ergodicity and strict Hausdorff gain

A conditional statement about two-sided oscillation on regular bases
gives strict dimension gain on every set of positive Haar measure.
-/

open MeasureTheory
open scoped ENNReal
open Set Filter Topology Real Manifold
open scoped ContDiff Manifold
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open InvariantGraphs.ExampleVertical
open LedrappierYoung.CatModel

namespace LedrappierYoung.Fourier
noncomputable section

open SmoothDynamics.GraphDimension

variable {a b c : ℝ} {F : X × Plane ≃ₜ X × Plane} {g : X → X × Plane}

theorem haar_graph (d : Data) (hg₀ : Continuous g) (hp : ∀ x, (g x).1 = x)
    (hi : ∀ x, F (g x) = g (base d.A x)) : HaarGraph F g := by
  have hg : MeasurePreserving g haar (haar.map g) := ⟨hg₀.measurable,rfl⟩
  have hF : Measurable F := F.continuous.measurable
  have hc : Function.Semiconj g (base d.A) F := fun x => (hi x).symm
  refine ⟨(Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).mpr inferInstance,
    ⟨measurable_fst,?_⟩,?_,hg.ergodic_of_ergodic_semiconj (ergodic_base d) hF hc,
    fun n hn => hg.ergodic_of_ergodic_semiconj (ergodic_iterate d hn)
      (hF.iterate n) (hc.iterate_right n)⟩
  · rw [Measure.map_map measurable_fst hg.measurable,
      show Prod.fst ∘ g = id from funext hp, Measure.map_id]
  · rw [Measure.support_eq_forall_isOpen]
    ext z
    constructor
    · intro hz
      by_contra hn
      have ho := (isCompact_range hg₀).isClosed.isOpen_compl
      have hp := hz (range g)ᶜ hn ho
      rw [Measure.map_apply hg.measurable ho.measurableSet] at hp
      simp at hp
    · rintro ⟨x,rfl⟩ U hx hU
      rw [Measure.map_apply hg.measurable hU.measurableSet]
      exact (hU.preimage hg₀).measure_pos haar ⟨x,hx⟩

theorem power_preimage (d : Data) (i : Bool) (hc : 1 < c) (hl : c < d.l) :
    ∃ s B ε : ℝ, 2 < s ∧ 0 < B ∧ 0 < ε ∧ ∀ x : X, ∀ r : ℝ, 0 < r → r < ε →
      haar.real (lift d i c ⁻¹' Metric.closedBall (lift d i c x) r) ≤ B * r ^ s := by
  obtain ⟨K,hK,ho⟩ := lift_excursions d i hc hl
  obtain ⟨C,hC⟩ := lift_holder d i hc hl
  exact Oscillation.power_mass_of_excursion regular_haar (ratio_mem d hc hl) hK C.property
    (g := lift d i c) (fun x y => by rw [Prod.dist_eq]; exact le_max_left _ _) hC.dist_le ho

theorem strict_dimension (d : Data) (i : Bool) (hc : 1 < c) (hl : c < d.l) :
    ENNReal.ofReal 2 < lowerHD (haar.map (lift d i c)) ∧
    ∀ S : Set X, 0 < haar S → ENNReal.ofReal 2 < dimH (lift d i c '' S) :=
  Oscillation.gain_of_power_bound (continuous_lift d i hc).measurable
    (by norm_num) (power_preimage d i hc hl)

end
end LedrappierYoung.Fourier
