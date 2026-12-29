module

public import PesinBridge.Conditioning
public import PesinBridge.GeneratingLaws

/-!
# Equality of one-step information determines the conditional laws

For two increasing partitions, suppose that inside each fine atom,
every future coarse label determines the fine label at the same time.
Then equality of one-step entropies propagates to all cylinders.
If the coarse partition generates, the two conditional laws agree.
-/

@[expose] public section

open MeasureTheory MeasurableSpace Filter Set
open SmoothDynamics.ConditionalCylinder SmoothDynamics.ConditionalTower
open SmoothDynamics.ConditionalPlaques

namespace InvariantGraphs

variable {X Y B : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    [mB : MeasurableSpace B] [StandardBorelSpace B]
    {μ : Measure X} [IsProbabilityMeasure μ] {a : X → Y} {b : X → B} {f : X ≃ X}

/-- Positive conditional atom masses with integrable Shannon information. -/
def FiniteStep (μ : Measure X) [IsProbabilityMeasure μ] (f : X ≃ X) (a : X → Y) : Prop :=
  (∀ᵐ x ∂μ, 0 < mass μ f a x 1) ∧ Integrable (fun x => -Real.log (mass μ f a x 1)) μ

/-- The information of the next label conditional on the present one.
Use with the finiteness condition above. -/
noncomputable def stepRate (μ : Measure X) [IsProbabilityMeasure μ] (f : X ≃ X)
    (a : X → Y) : ℝ := ∫ x, -Real.log (mass μ f a x 1) ∂μ

/-- The joint name separates points on a Borel set of full measure. -/
def NameGenerates (μ : Measure X) (f : X ≃ X) (a : X → Y) : Prop :=
  ∃ Z : Set X, MeasurableSet Z ∧ (∀ᵐ x ∂μ, x ∈ Z) ∧
    InjOn (fun x (n : ℕ) => a (f^[n] x)) Z

/-- One step suffices to compare the weights of any future cylinders. -/
theorem ae_cylinders_of_one_step (hf : MeasurePreserving f μ μ)
    (ha : Measurable a) (hb : Measurable b)
    (hia : mY.comap a ≤ (mY.comap a).comap f)
    (hib : mB.comap b ≤ (mB.comap b).comap f)
    (hpos : ∀ᵐ x ∂μ, 0 < mass μ f a x 1)
    (heq : ∀ᵐ x ∂μ, mass μ f b x 1 = mass μ f a x 1) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < mass μ f a x n ∧ mass μ f b x n = mass μ f a x n := by
  have hall : ∀ᵐ x ∂μ, ∀ j : ℕ, 0 < mass μ f a (f^[j] x) 1 ∧
      mass μ f b (f^[j] x) 1 = mass μ f a (f^[j] x) 1 :=
    ae_all_iff.mpr fun j => (hf.iterate j).quasiMeasurePreserving.ae (hpos.and heq)
  filter_upwards [hall, ae_product hf ha hia, ae_product hf hb hib] with x hx h₁ h₂ n
  rw [h₁ n, h₂ n]
  exact ⟨Finset.prod_pos fun i _ => (hx i).1, Finset.prod_congr rfl fun i _ => (hx i).2⟩

/-- The equality criterion for nested increasing partitions.
The last assumption expresses the identity of the two future atoms
within the conditioning fiber, only up to conditional null sets. -/
theorem entropy_rigidity (hf : MeasurePreserving f μ μ)
    (ha : Measurable a) (hb : Measurable b)
    (hia : mY.comap a ≤ (mY.comap a).comap f)
    (hib : mB.comap b ≤ (mB.comap b).comap f)
    (href : mY.comap a ≤ mB.comap b) (hgen : NameGenerates μ f a)
    (hfin : FiniteStep μ f a)
    (hcyl : ∀ᵐ x ∂μ, ∀ n : ℕ, atom f b x n =ᵐ[law μ b x] atom f a x n) :
    FiniteStep μ f b ∧ stepRate μ f b ≤ stepRate μ f a ∧
      (stepRate μ f b = stepRate μ f a ↔ ∀ᵐ x ∂μ, law μ b x = law μ a x) := by
  have hw : ∀ᵐ x ∂μ, ∀ n : ℕ, mass μ f b x n =
      (weight μ b (a ∘ f^[n]) x).toReal := by
    filter_upwards [hcyl] with x hx n using measureReal_congr (hx n)
  have he : (fun x => -Real.log (mass μ f b x 1)) =ᵐ[μ]
      (fun x => -Real.log (weight μ b (a ∘ f) x).toReal) :=
    hw.mono fun _ hx => congrArg (fun z => -Real.log z) (hx 1)
  obtain ⟨hq, hi, hle, hiff⟩ := conditioned_information ha hb href
    (ha.comp hf.measurable) hfin.1 hfin.2
  have hr : stepRate μ f b = ∫ x, -Real.log (weight μ b (a ∘ f) x).toReal ∂μ :=
    integral_congr_ae he
  refine ⟨⟨?_, hi.congr he.symm⟩, hr.trans_le hle, ?_⟩
  · filter_upwards [hq, hw] with x hx hy
    rwa [hy 1]
  rw [hr, show stepRate μ f a = ∫ x, -Real.log (weight μ a (a ∘ f) x).toReal ∂μ from rfl, hiff]
  constructor
  · intro h
    have hone : ∀ᵐ x ∂μ, mass μ f b x 1 = mass μ f a x 1 := by
      filter_upwards [hw, h] with x hx hy using (hx 1).trans hy
    have hall := ae_cylinders_of_one_step hf ha hb hia hib hfin.1 hone
    have hmap : ∀ᵐ x ∂μ, ∀ n : ℕ, (law μ b x).map (a ∘ f^[n]) =
        (law μ a x).map (a ∘ f^[n]) := by
      refine ae_all_iff.mpr fun n => ae_map_of_weights hb href
        (ha.comp (hf.measurable.iterate n)) ?_ ?_
      · filter_upwards [hall, hw] with x hx hy
        exact (hx n).1.trans_eq ((hx n).2.symm.trans (hy n))
      · filter_upwards [hall, hw] with x hx hy using (hy n).symm.trans (hx n).2
    obtain ⟨Z, hZ, hz, hsep⟩ := hgen
    filter_upwards [hmap, ae_ae_condExpKernel hb.comap_le hz,
      ae_ae_condExpKernel ha.comap_le hz] with x hx h₁ h₂
    exact eq_of_generating_maps _ _ hf.measurable ha hia hZ hsep h₁ h₂ hx
  · intro h
    filter_upwards [h] with x hx
    unfold weight
    rw [hx]

end InvariantGraphs
