import PesinBridge.PartialEntropy
import PesinBridge.Uniform

/-!
# Comparing the rates at different cuts

If two thresholds give the same entire leaves almost surely, the label
for the smaller threshold is also subordinate at the larger threshold.
This one direction suffices for uniqueness of the partial entropy.
-/

open Filter MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold
open SmoothDynamics.Pesin RenormalisationCLT.Pesin

namespace InvariantGraphs

section
variable {X Y : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {f : X ≃ X} {u v r s : ℝ} {a : X → Y}

theorem SubordinateMod.raise_cut (h : SubordinateMod μ f u a) (huv : u ≤ v)
    (hleaf : ∀ᵐ x ∂μ, FastLeaf f u x = FastLeaf f v x) : SubordinateMod μ f v a := by
  obtain ⟨S, hS, hs, h⟩ := h
  refine ⟨S, hS, hs, ?_⟩
  filter_upwards [h, hleaf] with x hx he
  obtain ⟨R, hR, hsub⟩ := hx.2
  rw [← he]
  refine ⟨hx.1, R, hR, ?_⟩
  rintro y ⟨hy, hyS⟩
  refine hsub ⟨fun i => (hy i).trans ?_, hyS⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg huv) (Nat.cast_nonneg i))) hR.le

variable [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ]

theorem HasFastEntropy.unique_of_leaf_eq (hr : HasFastEntropy μ f u r)
    (hs : HasFastEntropy μ f v s) (hleaf : ∀ᵐ x ∂μ, FastLeaf f u x = FastLeaf f v x) :
    r = s := by
  rcases le_total u v with h | h
  · obtain ⟨_, _, _, _, ha⟩ := hr.exists_label
    exact (hr.all_labels ha).unique
      (hs.all_labels ⟨ha.meas, ha.increasing, ha.sub.raise_cut h hleaf⟩)
  · obtain ⟨_, _, _, _, ha⟩ := hs.exists_label
    exact (hs.all_labels ha).unique
      (hr.all_labels ⟨ha.meas, ha.increasing, ha.sub.raise_cut h (hleaf.mono fun _ e => e.symm)⟩)
      |>.symm
end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Two rates realized in the same open Lyapunov gap coincide. -/
theorem HasFastEntropy.unique_in_gap {β σ a u v r s : ℝ}
    (F : C1PlusHolderDiffeo I M β) (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic F μ)
    (hgap : ∀ᵐ x ∂μ, IsLeast (exponentsAt I F x ∩ Ioi σ) a)
    (hu : u ∈ Ioo (max 0 σ) a) (hv : v ∈ Ioo (max 0 σ) a)
    (hr : HasFastEntropy μ F.toHomeomorph.toEquiv u r)
    (hs : HasFastEntropy μ F.toHomeomorph.toEquiv v s) : r = s :=
  hr.unique_of_leaf_eq hs ((ae_fastLeaf_gap_constant F μ he hgap).mono fun _ hx => hx u hu v hv)

end InvariantGraphs
