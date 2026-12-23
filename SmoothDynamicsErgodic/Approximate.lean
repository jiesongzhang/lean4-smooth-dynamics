/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamicsErgodic.Ambiguity
public import SmoothDynamicsErgodic.Exceptional
public import SmoothDynamicsErgodic.Recovery

/-!
# Approximate recovery of finite observations

The exceptional code records the symbol only outside a large set. Revealing
this code reduces the number of possible symbols to the bound valid on that
set. The entropy cost of the code is uniform in the measure-preserving map,
the conditioning σ-algebra and the known label.
-/

@[expose] public section

open MeasureTheory Set
open ErgodicTheory.Entropy

namespace SmoothDynamicsErgodic

private theorem measurableEq_prod (Z J : Type) [MeasurableSpace Z] [MeasurableEq Z]
    [MeasurableSpace J] [MeasurableEq J] : MeasurableEq (Z × J) := by
  constructor
  have he : diagonal (Z × J) =
      {p : (Z × J) × (Z × J) | p.1.1 = p.2.1} ∩ {p | p.1.2 = p.2.2} := by
    ext p
    exact Prod.ext_iff
  rw [he]
  exact (measurableSet_eq_fun measurable_fst.fst measurable_snd.fst).inter
    (measurableSet_eq_fun measurable_fst.snd measurable_snd.snd)

variable {X I : Type} [mX : MeasurableSpace X] [StandardBorelSpace X]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- If each known label leaves at most `M` possible observations on a large set,
then the conditional entropy is at most `log M` plus an arbitrarily small error. -/
theorem approximate_recovery {Y : X → I} {ε : ℝ} (hY : Measurable Y) (hε : 0 < ε) :
    ∃ δ > 0, ∀ K : Set X, MeasurableSet K → μ.real Kᶜ < δ →
      ∀ {Z : Type} [MeasurableSpace Z] [MeasurableEq Z]
        {S : X → X} (hS : MeasurePreserving S μ μ) {A : MeasurableSpace X} (_ : A ≤ mX)
        {W : X → Z} (_ : Measurable[A] W) {M : ℕ}, 1 ≤ M →
        (∀ x, S x ∈ K → ∃ s : Finset I, s.card ≤ M ∧
          ∀ y, S y ∈ K → W y = W x → Y (S y) ∈ s) →
        letI : MeasurableSpace X := mX
        condEntropy μ A ((symbolPartition μ hY).pulledBack hS).cells ≤ ε + Real.log M := by
  let _ : MeasurableSpace (Option I) := ⊤
  let _ : MeasurableSingletonClass (Option I) := ⟨fun _ => trivial⟩
  obtain ⟨δ, hδ, hd⟩ := exceptional_entropy (μ := μ) hY hε
  refine ⟨δ, hδ, fun K hK hmass => ?_⟩
  obtain ⟨E, hE, hcost, hcode⟩ := hd K hK hmass
  intro Z _ _ S hS A hA W hW M hM h
  let _ : MeasurableSpace X := mX
  let _ : MeasurableEq (Z × Option I) := measurableEq_prod Z (Option I)
  let P := (symbolPartition μ hY).pulledBack hS
  let Q := (symbolPartition μ hE).pullback hS
  have hQ : condEntropy μ A Q.cells ≤ ε :=
    (condEntropy_le hA Q).trans ((entropy_pullback hS _).le.trans hcost)
  refine (le_add_of_nonneg_right condEntropy_nonneg).trans
    ((condEntropy_add_condEntropy_sup hA P Q).le.trans (add_le_add hQ ?_))
  let B := A ⊔ generatedSigmaAlgebra μ Q
  let _ : MeasurableSpace X := mX
  have hB : B ≤ mX := sup_le hA (generatedSigmaAlgebra_le Q)
  have he : Measurable[generatedSigmaAlgebra μ Q] (E ∘ S) :=
    @measurable_to_countable _ _ _ _ (generatedSigmaAlgebra μ Q) _ fun x =>
      measurableSet_generatedSigmaAlgebra_cell Q (E (S x))
  have hw : Measurable[B] (fun x => (W x, E (S x))) :=
    (hW.mono le_sup_left le_rfl).prodMk (he.mono le_sup_right le_rfl)
  apply condEntropy_le_log_of_fiber hB (hY.comp hS.measurable) hw
  intro x
  by_cases hx : S x ∈ K
  · obtain ⟨s, hs, hlist⟩ := h x hx
    refine ⟨s, hs, fun y hy => ?_⟩
    obtain ⟨hw', he'⟩ := Prod.ext_iff.mp hy
    rcases hcode (S y) (S x) he' with hgood | heq
    · exact hlist y hgood.1 hw'
    · simpa only [Function.comp_apply, heq] using hlist x hx rfl
  · refine ⟨{Y (S x)}, by simpa using hM, fun y hy => ?_⟩
    exact Finset.mem_singleton.mpr
      ((hcode (S y) (S x) (Prod.ext_iff.mp hy).2).resolve_left fun hg => hx hg.2)

end SmoothDynamicsErgodic
