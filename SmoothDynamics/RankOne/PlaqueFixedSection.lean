/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.ReturnCoordinates

/-!
# The fixed section in the original plaque coordinates

The fixed-section construction is independent of the vertical coordinate
chosen to complete the quotient. Its graph is exactly the local fixed
locus of the original return.
-/

@[expose] public section

open Filter Function Metric Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι E Y V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {Q : ι → E → Y} {T : ι → E → E} {S : ι → V × E → E} {B : V →L[ℝ] V}

variable [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V]

/-- Return the section to the original plaque coordinates. The last
equivalence holds throughout a uniform neighborhood of the origins. -/
theorem PlaqueReturn.fixed_section_in_chart (A : PlaqueReturn Q T S B)
    {c : ι → E → Y × V} {e : ι → Y × V → E}
    (C : UniformSubmersionChart Q c e) (hQ : UniformSmall Q) :
    ∃ s : ι → Y → E, UniformlySmooth s ∧ (∀ i, s i 0 = 0) ∧
      UniformNear (fun i y ↦ Q i (s i y) = y) ∧
      UniformNear (fun i x ↦ T i x = x ↔ x = s i (Q i x)) := by
  obtain ⟨t, ht⟩ := (A.in_chart C).section_exists
  let s := fun i y ↦ e i (y, t i y)
  have hz (i) : ((0 : Y), t i 0) = 0 := Prod.ext rfl (ht.zero i)
  have hg := ht.graph.small hz
  have hf : UniformNear (fun i y ↦ T i (s i y) = s i y) := by
    refine (((A.return_pullback C).comp hg).and ht.fixed).mono ?_
    rintro i y ⟨hp, he⟩
    rw [he] at hp
    exact hp.symm
  refine ⟨s, C.smoothInv.comp ht.graph hz, fun i ↦ ?_, C.base_inv.comp hg, ?_⟩
  · exact (congrArg (e i) (hz i)).trans (C.zeroInv i)
  have hc := C.smooth.small C.zero
  refine ((C.left.and ((A.return_eq C).comp hc)).and
    ((ht.unique.comp hc).and (hf.comp hQ))).mono ?_
  rintro i x ⟨⟨hl, he⟩, hu, hfix⟩
  constructor
  · intro hx
    rw [hl, hx] at he
    have hh : returnInChart c e T i (c i x) = (c i x).2 :=
      (congrArg Prod.snd he).symm
    have hy := hu hh
    have hxy : c i x = (Q i x, t i (Q i x)) := by
      rw [← C.base]
      exact Prod.ext rfl hy
    exact hl.symm.trans (congrArg (e i) hxy)
  · intro hx
    exact (congrArg (T i) hx).trans (hfix.trans hx.symm)

/-- Existence and local uniqueness without any choice of submersion
coordinates as data. -/
theorem PlaqueReturn.fixed_section [TopologicalSpace ι] [CompactSpace ι]
    [FiniteDimensional ℝ E] (A : PlaqueReturn Q T S B)
    (hd : Module.finrank ℝ E = Module.finrank ℝ Y + Module.finrank ℝ V)
    (hq : ContinuousPlaqueDerivatives Q) (hz : ∀ i, Q i 0 = 0)
    (hs : ∀ i, Surjective (fderiv ℝ (Q i) 0)) :
    ∃ s : ι → Y → E, UniformlySmooth s ∧ (∀ i, s i 0 = 0) ∧
      UniformNear (fun i y ↦ Q i (s i y) = y) ∧
      UniformNear (fun i x ↦ T i x = x ↔ x = s i (Q i x)) := by
  obtain ⟨_, _, C⟩ := uniform_submersion_chart hd hq hz hs
  exact A.fixed_section_in_chart C (hq.smooth.small hz)

end SmoothDynamics.RankOne
