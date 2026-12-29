import TheoremBBridge.SpectrumVolumeLines

/-!
# Both Lyapunov limits on an invariant line

The inverse expansion at the image point is exactly reciprocal. Thus
the same nonzero vector has opposite exponents in the two directions,
even before any simplicity assumption on the ambient spectrum.
-/

open MeasureTheory Filter Manifold Bundle Set ErgodicTheory
open RenormalisationCLT.Pesin SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology ContDiff

namespace LedrappierYoung.InvariantTangentLine

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

section Inverse

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace E(d) M]
    [IsManifold I(d) 1 M] {T : M ≃ M} {L : ∀ x : M, Submodule ℝ (TangentSpace I(d) x)}

theorem span {f : M → M} (h : InvariantTangentLine d f L) {x : M}
    {v : TangentSpace I(d) x} (hv : v ∈ L x) (hn : v ≠ 0) : L x = ℝ ∙ v := by
  obtain ⟨w, _, hw⟩ := h.local_span x
  rw [hw.self_of_nhds.2] at hv ⊢
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have ha : a ≠ 0 := fun hz => hn (by rw [hz, zero_smul])
  exact (Submodule.span_singleton_smul_eq ha.isUnit _).symm

theorem inverse (h : InvariantTangentLine d T L) (hf : ContMDiff I(d) I(d) 1 T)
    (hi : ContMDiff I(d) I(d) 1 T.symm) : InvariantTangentLine d T.symm L := by
  refine ⟨h.local_span, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := T.surjective x
  obtain ⟨w, hw, hn⟩ := h.nontrivial y
  have hl := left_derivative hf hi y w
  have hne : mfderiv I(d) I(d) T y w ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hl
    exact hn hl.symm
  intro v hv
  rw [h.span (h.invariant y w hw) hne] at hv
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [map_smul, hl, T.symm_apply_apply]
  exact (L y).smul_mem a hw

variable [RiemannianBundle TX(d,M)]

theorem expansion_inverse (h : InvariantTangentLine d T L) (hf : ContMDiff I(d) I(d) 1 T)
    (hi : ContMDiff I(d) I(d) 1 T.symm) (x : M) :
    lineExpansion d T.symm L (T x) = (lineExpansion d T L x)⁻¹ := by
  obtain ⟨v, hv, hn⟩ := h.nontrivial x
  have hnorm : ‖mfderiv I(d) I(d) T.symm (T x) (mfderiv I(d) I(d) T x v)‖ = ‖v‖ := by
    let N (y : M) (w : TangentSpace I(d) y) : ℝ := ‖w‖
    change N (T.symm (T x)) (mfderiv I(d) I(d) T.symm (T x) (mfderiv I(d) I(d) T x v)) = N x v
    rw [left_derivative hf hi, T.symm_apply_apply]
  rw [(h.inverse hf hi).norm_eq _ (h.invariant x v hv), h.norm_eq _ hv, ← mul_assoc] at hnorm
  exact eq_inv_of_mul_eq_one_left
    (mul_right_cancel₀ (norm_ne_zero_iff.mpr hn) (hnorm.trans (one_mul ‖v‖).symm))

end Inverse

variable {d : ℕ} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace E(d) M] [IsManifold I(d) ∞ M] [RiemannianBundle TX(d,M)]
    {L : ∀ x : M, Submodule ℝ (TangentSpace I(d) x)} {μ : Measure M} {α : ℝ}

theorem exponent_inverse (f : C1PlusHolderDiffeo I(d) M α) (he : Ergodic f μ)
    (h : InvariantTangentLine d f L) :
    lineExponent d μ f.toHomeomorph.symm L = -lineExponent d μ f L := by
  have hi := h.expansion_inverse (T := f.toHomeomorph.toEquiv) f.holder.1 f.holder_symm.1
  unfold lineExponent
  rw [← he.toMeasurePreserving.integral_comp f.toHomeomorph.toMeasurableEquiv.measurableEmbedding,
    ← integral_neg]
  exact integral_congr_ae (.of_forall fun y => (congrArg Real.log (hi y)).trans (Real.log_inv _))

variable [CompactSpace M] [IsContMDiffRiemannianBundle I(d) ∞ E(d) TX(d,M)]
    [IsProbabilityMeasure μ]

theorem ae_pure_rate (f : C1PlusHolderDiffeo I(d) M α) (he : Ergodic f μ)
    (h : InvariantTangentLine d f L) :
    ∀ᵐ x ∂μ, ∀ v ∈ L x, v ≠ 0 →
      HasRate (tangentNorm d f x v) (lineExponent d μ f L) ∧
      HasRate (tangentNorm d f.toHomeomorph.symm x v) (-lineExponent d μ f L) := by
  have h' := h.inverse (T := f.toHomeomorph.toEquiv) f.holder.1 f.holder_symm.1
  have he' : Ergodic (pesinInverse f) μ := Ergodic.symm (e := f.toHomeomorph.toMeasurableEquiv) he
  rw [← h.exponent_inverse f he]
  filter_upwards [h.ae_line_rate f he, h'.ae_line_rate (pesinInverse f) he'] with x hx hx' v hv hn
  exact ⟨hx v hv hn, hx' v hv hn⟩

end LedrappierYoung.InvariantTangentLine
