import TheoremBBridge.SpectrumVolumeLines

/-!
# Passing both squared gaps to Lyapunov exponents

The same pointwise inequalities give the two strict averaged gaps
for every Borel probability. Neither direction needs a sign assumption
on the centre exponent.
-/

open MeasureTheory Manifold Bundle Filter Set
open RenormalisationCLT.Pesin
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {M : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)]

/-- The six rate comparisons used in the two signs of Theorem D. -/
structure RateWindow [MeasurableSpace M] (μ : Measure M) (f : M → M)
    (L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)) : Prop where
  hs : ∀ x, lineExpansion 3 f (L 0) x < lineExpansion 3 f (L 1) x
  hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x
  hu : ∀ x, 1 < lineExpansion 3 f (L 2) x
  ha : 2 * lineExponent 3 μ f (L 1) < lineExponent 3 μ f (L 2)
  hu_neg : ∀ x, lineExpansion 3 f (L 0) x < 1
  ha_neg : lineExponent 3 μ f (L 0) < 2 * lineExponent 3 μ f (L 1)

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    {μ : Measure M} [IsProbabilityMeasure μ] {α : ℝ}
    {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

theorem RateWindow.of_squared (f : C1PlusHolderDiffeo I(3) M α)
    (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (hs : ∀ x, lineExpansion 3 f (L 0) x < lineExpansion 3 f (L 1) x)
    (hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x)
    (hu : ∀ x, 1 < lineExpansion 3 f (L 2) x)
    (hup : ∀ x, lineExpansion 3 f (L 1) x ^ 2 < lineExpansion 3 f (L 2) x)
    (hl : ∀ x, lineExpansion 3 f (L 0) x < 1)
    (hlo : ∀ x, lineExpansion 3 f (L 0) x < lineExpansion 3 f (L 1) x ^ 2) :
    RateWindow μ f L := by
  refine ⟨hs,hsep,hu,?_,hl,?_⟩
  · simpa only [Nat.cast_ofNat] using
      (hL 1).exponent_lt_of_pow f (hL 2) 2 (μ := μ) (.of_forall hup)
  let u := fun x => Real.log (lineExpansion 3 f (L 0) x)
  let v := fun x => 2 * Real.log (lineExpansion 3 f (L 1) x)
  have hu' : Integrable u μ := (hL 0).log_integrable f
  have hv' : Integrable v μ := ((hL 1).log_integrable f).const_mul _
  have hp := (hL 0).expansion_pos (T := f.toHomeomorph.toEquiv) f.holder.1 f.holder_symm.1
  have hlt (x : M) : u x < v x := by
    have h := Real.log_lt_log (hp x) (hlo x)
    rw [Real.log_pow,Nat.cast_ofNat] at h
    exact h
  have hle : u ≤ᵐ[μ] v := .of_forall fun x => (hlt x).le
  unfold lineExponent
  rw [← integral_const_mul]
  refine (integral_mono_ae hu' hv' hle).lt_of_ne fun he => ?_
  obtain ⟨x,hx⟩ := ((integral_eq_iff_of_ae_le hu' hv' hle).mp he).exists
  exact (hlt x).ne hx

end LedrappierYoung.StrongArc
