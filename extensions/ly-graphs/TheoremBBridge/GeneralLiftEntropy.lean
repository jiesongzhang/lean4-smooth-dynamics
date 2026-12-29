import PesinBridge.LiftEntropy

/-!
# Entropy and the projection of conditional laws

A pulled-back base partition generally does not generate the extension.
We first compare all its future observations and only use the generating
hypothesis after projecting both probabilities back to the base.
-/

open MeasureTheory MeasurableSpace Filter Set
open SmoothDynamics.ConditionalCylinder SmoothDynamics.ConditionalTower
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTransport

namespace InvariantGraphs

section Observations

variable {X Y B : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    [mB : MeasurableSpace B] [StandardBorelSpace B]
    {μ : Measure X} [IsProbabilityMeasure μ] {a : X → Y} {b : X → B} {f : X ≃ X}

/-- Equality tests the whole family of future observations, even when
the coarser partition does not generate the ambient Borel space. -/
theorem entropy_observations (hf : MeasurePreserving f μ μ)
    (ha : Measurable a) (hb : Measurable b)
    (hia : mY.comap a ≤ (mY.comap a).comap f)
    (hib : mB.comap b ≤ (mB.comap b).comap f)
    (href : mY.comap a ≤ mB.comap b)
    (hfin : FiniteStep μ f a)
    (hcyl : ∀ᵐ x ∂μ, ∀ n : ℕ, atom f b x n =ᵐ[law μ b x] atom f a x n) :
    FiniteStep μ f b ∧ stepRate μ f b ≤ stepRate μ f a ∧
      (stepRate μ f b = stepRate μ f a ↔ ∀ᵐ x ∂μ, ∀ n : ℕ, (law μ b x).map (a ∘ f^[n]) =
        (law μ a x).map (a ∘ f^[n])) := by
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
    exact hmap
  · intro h
    filter_upwards [h] with x hx
    have he := congrArg (fun ρ : Measure Y => ρ {(a ∘ f) x}) (hx 1)
    change (law μ b x).map (a ∘ f) {(a ∘ f) x} =
      (law μ a x).map (a ∘ f) {(a ∘ f) x} at he
    rw [Measure.map_apply (ha.comp hf.measurable) (measurableSet_singleton _),
      Measure.map_apply (ha.comp hf.measurable) (measurableSet_singleton _)] at he
    exact congrArg ENNReal.toReal he

end Observations

variable {M N Y B : Type} [MeasurableSpace M] [StandardBorelSpace M]
    [MeasurableSpace N] [StandardBorelSpace N]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    [mB : MeasurableSpace B] [StandardBorelSpace B]
    {μ : Measure M} [IsProbabilityMeasure μ] {ν : Measure N} [IsProbabilityMeasure ν]
    {a : M → Y} {b : N → B} {f : M ≃ M} {F : N ≃ N} {proj : N → M}

/-- One-step finiteness and entropy are unchanged by pulling a label back. -/
theorem factor_step (hp : MeasurePreserving proj ν μ) (hf : Measurable f)
    (hfac : Function.Semiconj proj F f) (ha : Measurable a) (hfin : FiniteStep μ f a) :
    FiniteStep ν F (a ∘ proj) ∧ stepRate ν F (a ∘ proj) = stepRate μ f a := by
  have hw : ∀ᵐ z ∂ν, mass ν F (a ∘ proj) z 1 = mass μ f a (proj z) 1 := by
    filter_upwards [ae_map_law hp ha] with z hz
    have he : proj ⁻¹' atom f a (proj z) 1 = atom F (a ∘ proj) z 1 := by
      ext w
      simp only [mem_preimage, atom, mem_ofPred_eq, Function.comp_apply,
        hfac.iterate_right 1 w, hfac.iterate_right 1 z]
    unfold mass Measure.real
    rw [← hz, Measure.map_apply hp.measurable (measurableSet_atom hf ha _ _), he]
  have he : (fun z => -Real.log (mass ν F (a ∘ proj) z 1)) =ᵐ[ν]
      (fun x => -Real.log (mass μ f a x 1)) ∘ proj :=
    hw.mono fun _ h => congrArg (fun u => -Real.log u) h
  refine ⟨⟨?_, (hp.integrable_comp_of_integrable hfin.2).congr he.symm⟩, ?_⟩
  · filter_upwards [hw, hp.quasiMeasurePreserving.ae hfin.1] with z hz hx using hx.trans_eq hz.symm
  · refine (integral_congr_ae he).trans ?_
    have hm := integral_map hp.measurable.aemeasurable
      (f := fun x => -Real.log (mass μ f a x 1))
      (show AEStronglyMeasurable _ (ν.map proj) by rw [hp.map_eq]; exact hfin.2.1)
    rw [hp.map_eq] at hm
    exact hm.symm


omit [MeasurableSpace M] [StandardBorelSpace M] [MeasurableSpace N] [StandardBorelSpace N]
  [StandardBorelSpace Y] in
theorem factor_increasing (hfac : Function.Semiconj proj F f)
    (hi : mY.comap a ≤ (mY.comap a).comap f) :
    mY.comap (a ∘ proj) ≤ (mY.comap (a ∘ proj)).comap F := by
  rw [MeasurableSpace.comap_comp, Function.comp_assoc,
    show proj ∘ F = f ∘ proj from funext hfac, ← Function.comp_assoc,
    ← MeasurableSpace.comap_comp, ← MeasurableSpace.comap_comp]
  rw [MeasurableSpace.comap_comp] at hi
  exact MeasurableSpace.comap_mono hi

/-- The generator is required on the base only. -/
theorem conditional_invariance_of_factor (hp : MeasurePreserving proj ν μ)
    (hf : Measurable f) (hF : MeasurePreserving F ν ν) (hfac : Function.Semiconj proj F f)
    (ha : Measurable a) (hia : mY.comap a ≤ (mY.comap a).comap f)
    (hgen : NameGenerates μ f a) (hfin : FiniteStep μ f a)
    (hb : Measurable b) (hib : mB.comap b ≤ (mB.comap b).comap F)
    (href : mY.comap (a ∘ proj) ≤ mB.comap b)
    (hcyl : ∀ᵐ z ∂ν, ∀ n : ℕ, atom F b z n =ᵐ[law ν b z] atom F (a ∘ proj) z n) :
    FiniteStep ν F b ∧ stepRate ν F b ≤ stepRate μ f a ∧
      (stepRate ν F b = stepRate μ f a ↔
        ∀ᵐ z ∂ν, (law ν b z).map proj = law μ a (proj z)) := by
  obtain ⟨hpfin, hpr⟩ := factor_step hp hf hfac ha hfin
  obtain ⟨hbf, hle, hiff⟩ := entropy_observations hF (ha.comp hp.measurable) hb
    (factor_increasing hfac hia) hib href hpfin hcyl
  rw [← hpr]
  refine ⟨hbf, hle, hiff.trans ?_⟩
  have he (n : ℕ) (ρ : Measure N) :
      ρ.map ((a ∘ proj) ∘ F^[n]) = (ρ.map proj).map (a ∘ f^[n]) := by
    rw [Measure.map_map (ha.comp (hf.iterate n)) hp.measurable]
    exact congrArg (fun g : N → Y => ρ.map g) (funext fun z =>
      congrArg a (hfac.iterate_right n z))
  constructor
  · intro h
    obtain ⟨Z, hZ, hz, hsep⟩ := hgen
    have hz' := hp.quasiMeasurePreserving.ae hz
    filter_upwards [h, ae_map_law hp ha, ae_ae_condExpKernel hb.comap_le hz',
      hp.quasiMeasurePreserving.ae (ae_ae_condExpKernel ha.comap_le hz)] with z h1 h2 h3 h4
    have : IsProbabilityMeasure ((law ν b z).map proj) :=
      (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr inferInstance
    refine eq_of_generating_maps _ _ hf ha hia hZ hsep
      ((ae_map_iff hp.measurable.aemeasurable hZ).mpr h3) h4 ?_
    intro n
    specialize h1 n
    rwa [he, he, h2] at h1
  · intro h
    filter_upwards [h, ae_map_law hp ha] with z h1 h2 n
    rw [he, he, h1, h2]

end InvariantGraphs
