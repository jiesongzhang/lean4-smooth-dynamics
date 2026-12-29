import PesinBridge.TubePositive

/-!
# Area increments of a forward-iterated plaque

Transporting the parametrization along the orbit keeps the same domain.
The tube topology persists under transport, so the intrinsic logarithmic
Jacobian is the increment of the logarithmic area of this single family.
-/

open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold MeasureTheory
open SmoothDynamics.Pesin RenormalisationCLT.Pesin
open RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

namespace InvariantGraphs

/-- Forward iteration preserves the neighborhood basis of backward tubes. -/
theorem TubeTopology.iterate {X U : Type*} [MetricSpace X] [TopologicalSpace U]
    {T : X ≃ X} {t : ℝ} {P : U → X} (h : TubeTopology T t P) (hc : Continuous T)
    (j : ℕ) : TubeTopology T t (T^[j] ∘ P) := by
  intro u
  constructor
  · intro W hW
    obtain ⟨R, hR, hsub⟩ := (h u).1 W hW
    refine ⟨R / Real.exp (-t * j), by positivity, ?_⟩
    intro y hy
    have hl : Function.LeftInverse (⇑T.symm) (⇑T) := T.symm_apply_apply
    have hr : Function.LeftInverse (⇑T) (⇑T.symm) := T.apply_symm_apply
    have htail := tube_tail hy j
    rw [Function.comp_apply, hl.iterate j (P u), div_mul_cancel₀ _ (Real.exp_pos _).ne'] at htail
    obtain ⟨v, hv, he⟩ := hsub htail
    exact ⟨v, hv, (congrArg T^[j] he).trans (hr.iterate j y)⟩
  · intro R hR
    obtain ⟨r, hr, hmap⟩ := exists_iterate_mapsTo_tube (t := t) hc j (P u) hR
    exact mem_of_superset ((h u).2 r hr) fun _ hx => hmap hx

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {k : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [RiemannianBundle R(k,M)] {α : ℝ}

/-- Forward image with the original parameter space and the transported immersion. -/
noncomputable def iteratePlaque (f : C1PlusHolderDiffeo I(k) M α)
    (L : ImmersedLeaf I(k) M α) (j : ℕ) : ImmersedLeaf I(k) M α where
  dim := L.dim
  param := f^[j] ∘ L.param
  holder := IsC1PlusHolder.comp f.β_pos.le (f.holder.iterate f.β_pos.le j) L.holder
  injective := (f.toHomeomorph.injective.iterate j).comp L.injective
  immersion := by
    intro u
    induction j with
    | zero => exact L.immersion u
    | succ j ih =>
      have h := IsC1PlusHolder.comp f.β_pos.le (f.holder.iterate f.β_pos.le j) L.holder
      rw [Function.iterate_succ', Function.comp_assoc, mfderiv_comp _
        (f.holder.1.mdifferentiableAt one_ne_zero) (h.1.mdifferentiableAt one_ne_zero)]
      exact (f.toDiffeomorph.mfderivToContinuousLinearEquiv one_ne_zero _).injective.comp ih

variable [IsManifold I(k) ∞ M] [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I(k) M]
    [IsContinuousRiemannianBundle E(k) R(k,M)]

/-- The logarithmic Jacobian at time `j` equals the change in log area
between the iterates `j` and `j+1` at the original parameter. -/
theorem tubeLogJacobian_iterate (f : C1PlusHolderDiffeo I(k) M α)
    (L : ImmersedLeaf I(k) M α) {t : ℝ} (htop : TubeTopology f.toHomeomorph.toEquiv t L.param)
    (u : E(L.dim)) (j : ℕ) :
    tubeLogJacobian f.toHomeomorph.toEquiv t L.dim (f^[j] (L.param u)) =
      Real.log (plaqueAreaJacobian I(k) (f^[j+1] ∘ L.param) u) -
        Real.log (plaqueAreaJacobian I(k) (f^[j] ∘ L.param) u) := by
  let P := iteratePlaque f L j
  have ht : TubeTopology f.toHomeomorph.toEquiv t P.param :=
    htop.iterate f.toHomeomorph.continuous j
  have hD : Function.Injective (plaqueTangentMap I(k) P.param u) :=
    (P.immersion u).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm.injective
  have hp := (P.holder.1 u).mdifferentiableAt one_ne_zero
  have hf := (f.holder.1 (P.param u)).mdifferentiableAt one_ne_zero
  have hJ := ht.transportJacobian f P u
  rw [plaqueTransportJacobian_eq_div I(k) I(k) hp hf hD] at hJ
  have hD' : Function.Injective (plaqueTangentMap I(k) (f ∘ P.param) u) := by
    rw [plaqueTangentMap_comp I(k) I(k) hp hf]
    exact (f.toDiffeomorph.mfderivToContinuousLinearEquiv one_ne_zero _).injective.comp hD
  rw [Function.iterate_succ', Function.comp_assoc]
  exact (Real.log_exp _).symm.trans ((congrArg Real.log hJ).trans
    (Real.log_div (plaqueAreaJacobian_pos I(k) hD').ne' (plaqueAreaJacobian_pos I(k) hD).ne'))

end InvariantGraphs
