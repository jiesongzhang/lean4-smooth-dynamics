import PesinBridge.FastAtoms
import PesinBridge.FastPartition
import SmoothDynamics.ConditionalCylinder

/-!
# A measurable outer radius for fast atoms

Pull the entire atom back until its center hits the uniform block. The
first hitting time is measurable, so a radius depending on this integer
is measurable without projecting an arbitrary family of atom inclusions.
-/

open Filter MeasureTheory Set RenormalisationCLT.Pesin
open scoped NNReal

namespace InvariantGraphs

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X ≃ X} {t : ℝ} {P : MeasurablePartition X}

/-- The outer tube radius can be selected measurably, using only the visits
to a single block and the increasing property of the fast partition. -/
theorem FastAtoms.measurable_outer (p : FastAtoms μ f t P) (he : Ergodic f μ)
    (ht : 0 < t) {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∃ H : X → ℕ, Measurable H ∧ ∀ᵐ x ∂μ, P.atom x ⊆ Tube f t (H x) x := by
  classical
  have hi : Measurable f.symm :=
    hf.continuous.continuous_symm_of_equiv_compact_to_t2.measurable
  obtain ⟨R, D, hm, hp, hD⟩ := p.block
  let A := ⋃ n : ℕ, (f.symm^[n]) ⁻¹' D
  have hA : MeasurableSet A := .iUnion fun n => (hi.iterate n) hm
  let W := fun (x : X) (n : ℕ) => f.symm^[n] x ∈ D ∨ x ∉ A
  have hW (x : X) : ∃ n, W x n := by
    by_cases hx : x ∈ A
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr hx⟩
  let N := fun x => Nat.find (hW x)
  have hN : Measurable N := measurable_find hW fun n => ((hi.iterate n) hm).union hA.compl
  let B := fun n : ℕ => max (Metric.diam (univ : Set X)) R * Real.exp (t * n)
  let H := fun n : ℕ => ⌈B n⌉₊
  refine ⟨H ∘ N, (measurable_of_countable H).comp hN, ?_⟩
  filter_upwards [ae_frequently_backward_mem he hi hm hp.ne'] with x hx
  have hxA : x ∈ A := mem_iUnion.mpr hx.exists
  have hn : f.symm^[N x] x ∈ D := (Nat.find_spec (hW x)).resolve_right (not_not.mpr hxA)
  intro y hy
  have hy' : f.symm^[N x] y ∈ P.atom (f.symm^[N x] x) := by
    apply SmoothDynamics.ConditionalCylinder.antitone p.increasing (f.symm^[N x] x)
      (Nat.zero_le (N x))
    change P.index (f^[N x] (f.symm^[N x] y)) = P.index (f^[N x] (f.symm^[N x] x))
    have hl : Function.LeftInverse (⇑f) (⇑f.symm) := f.apply_symm_apply
    rw [hl.iterate (N x) y, hl.iterate (N x) x]
    exact hy
  exact tube_mono (Nat.le_ceil (B (N x))) (tube_of_backward_visit ht (hD _ hn hy'))

end InvariantGraphs
