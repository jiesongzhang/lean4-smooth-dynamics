module

public import PesinBridge.EntropyRigidity
import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!
# Conditional cylinder masses for the join of increasing labels

Compute the mass of a future joint atom under the present conditional
law of the first label, first conditioning on the present joint label
and then, independently, on the future first label. Both products are
valid even if some of the conditional masses vanish.
-/

@[expose] public section

open MeasureTheory MeasurableSpace ProbabilityTheory Filter Set
open SmoothDynamics.ConditionalCylinder SmoothDynamics.ConditionalPlaques
open SmoothDynamics.ConditionalTower SmoothDynamics.ConditionalTransport

namespace InvariantGraphs

variable {X Y B : Type*} [mY : MeasurableSpace Y] [mB : MeasurableSpace B]
    {a : X → Y} {b : X → B} {f : X ≃ X}

/-- Joining increasing labels preserves increasingness. -/
theorem increasing_join (hia : mY.comap a ≤ (mY.comap a).comap f)
    (hib : mB.comap b ≤ (mB.comap b).comap f) :
    (mY.prod mB).comap (fun x => (a x, b x)) ≤
      ((mY.prod mB).comap (fun x => (a x, b x))).comap f := by
  rw [comap_prodMk, MeasurableSpace.comap_sup]
  exact sup_le_sup hia hib

variable [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- Swapping the two labels leaves the conditional cylinder mass unchanged
pointwise, since both the conditioning σ-algebra and the event coincide. -/
theorem mass_join_comm (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X ≃ X) (a : X → Y) (b : X → B) (x : X) (n : ℕ) :
    mass μ f (fun y => (a y, b y)) x n = mass μ f (fun y => (b y, a y)) x n := by
  have he : (mY.prod mB).comap (fun y => (a y, b y)) =
      (mB.prod mY).comap (fun y => (b y, a y)) := by
    rw [comap_prodMk, comap_prodMk, sup_comm]
  have hl : law μ (fun y => (a y, b y)) x = law μ (fun y => (b y, a y)) x :=
    congrArg (fun m => condExpKernel μ m x) he
  unfold mass
  rw [hl]
  congr 1
  ext y
  simp only [atom, mem_ofPred_eq, Prod.mk.injEq, and_comm]

variable [StandardBorelSpace Y] [StandardBorelSpace B]

/-- Conditional mass identity at all finite horizons on one conull set. -/
theorem join_mass_iterate (hf : MeasurePreserving f μ μ) (ha : Measurable a)
    (hb : Measurable b) (hia : mY.comap a ≤ (mY.comap a).comap f)
    (hib : mB.comap b ≤ (mB.comap b).comap f) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, mass μ f (fun y => (a y, b y)) x n * (weight μ a b x).toReal =
      mass μ f a x n * (weight μ a b (f^[n] x)).toReal := by
  let j (y : X) := (a y, b y)
  have hj : Measurable j := ha.prodMk hb
  have href : mY.comap a ≤ (mY.prod mB).comap j := by
    unfold j
    rw [comap_prodMk]
    exact le_sup_left
  refine ae_all_iff.mpr fun n => ?_
  have hfn := hf.iterate n
  filter_upwards [ae_same_label (μ := μ) ha, ae_real_inter_fiber (μ := μ) hj href,
    ae_real_inter_fiber (μ := μ) (ha.comp hfn.measurable) (iterate_le hia n),
    ae_map_law hfn ha] with x hx hfirst hsecond hmap
  have he : {y | j y = j x} =ᵐ[law μ a x] {y | b y = b x} := by
    filter_upwards [hx] with y hy
    simp only [j, Prod.mk.injEq, hy, true_and]
  have hsub : atom f j x n ⊆ {y | j y = j x} :=
    antitone (increasing_join hia hib) x (Nat.zero_le n)
  have h₁ := hfirst (atom f j x n) (measurableSet_atom hf.measurable hj x n)
  rw [inter_eq_left.mpr hsub, measureReal_congr he, mul_comm] at h₁
  have h₂ := hsecond (atom f b x n) (measurableSet_atom hf.measurable hb x n)
  have hset : atom f b x n ∩ {y | (a ∘ f^[n]) y = (a ∘ f^[n]) x} = atom f j x n := by
    ext y
    simp only [atom, j, mem_inter_iff, mem_ofPred_eq, Function.comp_apply,
      Prod.mk.injEq, and_comm]
  have hw : (law μ (a ∘ f^[n]) x).real (atom f b x n) = (weight μ a b (f^[n] x)).toReal := by
    unfold weight
    rw [← hmap, Measure.map_apply hfn.measurable (measurableSet_eq_fun hb measurable_const)]
    rfl
  rw [hset, hw] at h₂
  exact h₁.symm.trans h₂

/-- One step of the join, relative to the first label. -/
theorem join_mass (hf : MeasurePreserving f μ μ) (ha : Measurable a)
    (hb : Measurable b) (hia : mY.comap a ≤ (mY.comap a).comap f)
    (hib : mB.comap b ≤ (mB.comap b).comap f) :
    ∀ᵐ x ∂μ, mass μ f (fun y => (a y, b y)) x 1 * (weight μ a b x).toReal =
      mass μ f a x 1 * (weight μ a b (f x)).toReal :=
  (join_mass_iterate hf ha hb hia hib).mono fun _ hx => hx 1

/-- The same joint label, now relative to the second label. -/
theorem join_mass_swap (hf : MeasurePreserving f μ μ) (ha : Measurable a)
    (hb : Measurable b) (hia : mY.comap a ≤ (mY.comap a).comap f)
    (hib : mB.comap b ≤ (mB.comap b).comap f) :
    ∀ᵐ x ∂μ, mass μ f (fun y => (a y, b y)) x 1 * (weight μ b a x).toReal =
      mass μ f b x 1 * (weight μ b a (f x)).toReal := by
  filter_upwards [join_mass hf hb ha hib hia] with x hx
  rwa [mass_join_comm]

end InvariantGraphs
