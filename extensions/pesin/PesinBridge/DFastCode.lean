import PesinBridge.LiftEntropy
import PesinBridge.JoinMass

/-!
# An increasing refinement from the fast-equivalence code in Theorem D

The time-zero base label already determines the entire base past.
We append only the past of the extra code. On a conull set invariant
under the inverse map its past adds no distinction beyond the fast-leaf
relation at time zero. The construction follows the backward-relation
argument in `PesinBridge.LiftLabel`, keeping the concrete label space.
-/

open Filter MeasureTheory MeasurableSpace Set
open SmoothDynamics.Subordinate SmoothDynamics.FastLeaves

namespace InvariantGraphs

/-- Only the auxiliary code needs a history. No regularity of the lifted
map beyond its equivariance with the section is required. -/
theorem fastRefinement_past_code {X Z A G : Type}
    [MeasurableSpace X] [StandardBorelSpace X] [MetricSpace Z]
    [mA : MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace G] [StandardBorelSpace G]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X ≃ X} {F : Z ≃ Z}
    {φ : X → Z} {τ : ℝ} {a : X → A} (hf : MeasurePreserving f μ μ)
    (hi : Measurable f.symm) (hφ : Function.Semiconj φ f F)
    (ha : Measurable a) (hinc : mA.comap a ≤ (mA.comap a).comap f)
    {g : X → G} (hg : Measurable g) {U : Set X} (hu : ∀ᵐ x ∂μ, x ∈ U)
    (heq : ∀ x ∈ U, ∀ y ∈ U, a x = a y → (g x = g y ↔ φ y ∈ FastLeaf F τ (φ x))) :
    FastRefinement μ f F τ φ a (fun x => (a x, past f g x)) := by
  let V := {x : X | ∀ n : ℕ, f.symm^[n] x ∈ U}
  have hp : MeasurePreserving f.symm μ μ :=
    MeasurePreserving.symm ⟨f, hf.measurable, hi⟩ hf
  have hv : ∀ᵐ x ∂μ, x ∈ V :=
    ae_all_iff.mpr fun n => (hp.iterate n).quasiMeasurePreserving.ae hu
  have hb : Function.Semiconj φ f.symm F.symm := by
    intro x
    apply F.injective
    rw [← hφ, f.apply_symm_apply, F.apply_symm_apply]
  have hstep {x y : X} (h : a x = a y) : a (f.symm x) = a (f.symm y) := by
    rw [comap_comp] at hinc
    have hm : Measurable[mA.comap (a ∘ f)] a := measurable_iff_comap_le.mpr hinc
    exact hm.factorsThrough (by simp only [Function.comp_apply, Equiv.apply_symm_apply, h])
  refine ⟨ha.prodMk (measurable_past hi hg), ?_, increasing_join hinc (increasing f g),
    V, hv, ?_⟩
  · change mA.comap a ≤ (mA.prod MeasurableSpace.pi).comap (fun x => (a x, past f g x))
    rw [comap_prodMk]
    exact le_sup_left
  intro x hx y hy
  constructor
  · intro h
    have h₁ : a y = a x := congrArg Prod.fst h
    have h₂ : g y = g x := congrFun (congrArg Prod.snd h) 0
    exact ⟨h₁, (heq x (hx 0) y (hy 0) h₁.symm).mp h₂.symm⟩
  · rintro ⟨hxy, hleaf⟩
    refine Prod.ext hxy (funext fun n => ?_)
    have hiter : a (f.symm^[n] x) = a (f.symm^[n] y) ∧
        φ (f.symm^[n] y) ∈ FastLeaf F τ (φ (f.symm^[n] x)) := by
      induction n with
      | zero => exact ⟨hxy.symm, hleaf⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        refine ⟨hstep ih.1, ?_⟩
        rw [hb, hb, fastLeaf_eq, mem_symm_apply_iff, ← fastLeaf_eq]
        exact ih.2
    exact ((heq _ (hx n) _ (hy n) hiter.1).mpr hiter.2).symm

/-- Specialization to a countable Boolean code for the relative fast
relation. The output space is independent of any choices of points. -/
theorem fastRefinement_of_code {X Z : Type}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [MetricSpace Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X ≃ X} {F : Z ≃ Z} {φ : X → Z}
    {τ : ℝ} {a : X → ℕ → Bool} (hf : MeasurePreserving f μ μ)
    (hi : Continuous f.symm) (hφ : Function.Semiconj φ f F) (ha : Measurable a)
    (hinc : MeasurableSpace.pi.comap a ≤ (MeasurableSpace.pi.comap a).comap f)
    {g : X → ℕ → ℕ → Bool} (hg : Measurable g) {U : Set X} (hu : ∀ᵐ x ∂μ, x ∈ U)
    (heq : ∀ x ∈ U, ∀ y ∈ U, a x = a y → (g x = g y ↔ φ y ∈ FastLeaf F τ (φ x))) :
    ∃ b : X → (ℕ → Bool) × (ℕ → ℕ → ℕ → Bool), FastRefinement μ f F τ φ a b :=
  ⟨_, fastRefinement_past_code hf hi.measurable hφ ha hinc hg hu heq⟩

end InvariantGraphs
