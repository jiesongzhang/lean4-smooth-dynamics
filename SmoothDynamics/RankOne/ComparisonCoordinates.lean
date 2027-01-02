/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.ReturnCoordinates
public import SmoothDynamics.RankOne.UniformComparison

/-!
# Comparison before straightening the quotient

The input identities concern maps in the original plaque coordinates.
After straightening each quotient, the uniform fixed-section argument
applies. Composing with the source chart and the target inverse chart
gives estimates back in the original coordinates.
-/

@[expose] public section

open Filter Function Metric Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι E Y V : Type*}
  [NormedAddCommGroup E]
  [NormedAddCommGroup Y]
  [NormedAddCommGroup V]
variable {F Z : Type*} [NormedAddCommGroup F] [NormedAddCommGroup Z]

/-- A centered comparison over the indicated base map, intertwining the
return and the vertical movement on uniform neighborhoods. -/
structure PlaqueIntertwining (Q : ι → E → Y) (T : ι → E → E) (S : ι → V × E → E)
    (Q' : ι → F → Z) (T' : ι → F → F) (S' : ι → V × F → F)
    (H : ι → E → F) (b : ι → Y → Z) : Prop where
  small : UniformSmall H
  base : UniformNear (fun i x ↦ Q' i (H i x) = b i (Q i x))
  intertwines : UniformNear (fun i x ↦ H i (T i x) = T' i (H i x))
  moves : UniformNear (fun i p ↦ H i (S i p) = S' i (p.1, H i p.2))

/-- The comparison expressed in the two product charts. -/
def comparisonInChart (c' : ι → F → Z × V) (e : ι → Y × V → E)
    (H : ι → E → F) (i : ι) (z : Y × V) : Z × V :=
  c' i (H i (e i z))

namespace PlaqueIntertwining

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ Y]
  [NormedSpace ℝ Z] [NormedSpace ℝ V]

variable {Q : ι → E → Y} {T : ι → E → E} {S : ι → V × E → E} {B : V →L[ℝ] V} {B' : V →L[ℝ] V}
  {Q' : ι → F → Z} {T' : ι → F → F} {S' : ι → V × F → F}
  {H : ι → E → F} {b : ι → Y → Z}
  {c : ι → E → Y × V} {e : ι → Y × V → E}
  {c' : ι → F → Z × V} {e' : ι → Z × V → F}
  (P : PlaqueIntertwining Q T S Q' T' S' H b)
  (A : PlaqueReturn Q T S B) (A' : PlaqueReturn Q' T' S' B')
  (C : UniformSubmersionChart Q c e) (C' : UniformSubmersionChart Q' c' e')

include P A A' C C'

/-- The first component of the comparison is determined by the base,
and the two remaining identities are unchanged in the new coordinates. -/
theorem in_chart :
    UniformPlaqueComparison (returnInChart c e T) (actionInChart c e S)
      (returnInChart c' e' T') (actionInChart c' e' S') (comparisonInChart c' e H) b := by
  have he := C.smoothInv.small C.zeroInv
  have hh : UniformSmall (fun i z ↦ H i (e i z)) := P.small.comp he
  have hg : UniformSmall (comparisonInChart c' e H) := (C'.smooth.small C'.zero).comp hh
  have hl : UniformNear (fun i z ↦ e' i (comparisonInChart c' e H i z) = H i (e i z)) :=
    C'.left.comp hh
  refine ⟨hg, ?_, ?_, ?_⟩
  · exact ((P.base.comp he).and C.base_inv).mono fun i _ h ↦
      (C'.base i _).trans (h.1.trans (congrArg (b i) h.2))
  · refine (((A.return_pullback C).and (P.intertwines.comp he)).and
      (((A'.return_eq C').comp hg).and hl)).mono ?_
    rintro i z ⟨⟨hz, ht⟩, ht', heq⟩
    rw [heq] at ht'
    change c' i (H i (e i (z.1, returnInChart c e T i z))) = _
    rw [hz, ht]
    exact ht'
  · have hx := C.with_parameter.small (fun i ↦ by simp [C.zeroInv])
    have hf : UniformSmall (fun _ : ι ↦ (Prod.fst : V × (Y × V) → V)) :=
      (UniformlySmooth.linear (ContinuousLinearMap.fst ℝ V (Y × V))).small (fun _ ↦ rfl)
    have hs : UniformSmall (fun _ : ι ↦ (Prod.snd : V × (Y × V) → Y × V)) :=
      (UniformlySmooth.linear (ContinuousLinearMap.snd ℝ V (Y × V))).small (fun _ ↦ rfl)
    have hp : UniformSmall (fun i (p : V × (Y × V)) ↦ (p.1, comparisonInChart c' e H i p.2)) :=
      hf.prodMk (hg.comp hs)
    refine (((A.action_pullback C).and (P.moves.comp hx)).and
      (((A'.action_eq C').comp hp).and (hl.comp hs))).mono ?_
    rintro i p ⟨⟨hz, ht⟩, ht', heq⟩
    rw [heq] at ht'
    change c' i (H i (e i (p.2.1, actionInChart c e S i p))) = _
    rw [hz, ht]
    exact ht'

variable [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ V]

/-- Transport the uniform smoothness statement through the chosen charts. -/
theorem smooth_iff_in_charts : UniformlySmooth H ↔ UniformlySmooth b := by
  have h := P.in_chart A A' C C'
  constructor
  · intro hH
    have hd := hH.comp C.smoothInv C.zeroInv
    exact h.base_smooth (C'.smooth.comp hd (fun i ↦ by simp [C.zeroInv, P.small.zero]))
  · intro hb
    have hg := h.smooth (A.in_chart C) (A'.in_chart C') hb
    have hd := hg.comp C.smooth C.zero
    have h₀ (i) : (comparisonInChart c' e H i ∘ c i) 0 = 0 := by
      simp [comparisonInChart, C.zero, C.zeroInv, P.small.zero, C'.zero]
    refine (C'.smoothInv.comp hd h₀).congr ((C.left.and (C'.left.comp P.small)).mono ?_)
    rintro i x ⟨hx, hy⟩
    simp only [comp_apply, comparisonInChart, hx]
    exact hy

omit C C' in
/-- Comparison on neutral plaques in arbitrary Euclidean plaque coordinates.
The quotients need only be submersions with continuous plaque derivatives. -/
theorem smooth_iff [TopologicalSpace ι] [CompactSpace ι]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hd : Module.finrank ℝ E = Module.finrank ℝ Y + Module.finrank ℝ V)
    (hd' : Module.finrank ℝ F = Module.finrank ℝ Z + Module.finrank ℝ V)
    (hq : ContinuousPlaqueDerivatives Q) (hz : ∀ i, Q i 0 = 0)
    (hs : ∀ i, Surjective (fderiv ℝ (Q i) 0))
    (hq' : ContinuousPlaqueDerivatives Q') (hz' : ∀ i, Q' i 0 = 0)
    (hs' : ∀ i, Surjective (fderiv ℝ (Q' i) 0)) :
    UniformlySmooth H ↔ UniformlySmooth b := by
  obtain ⟨_, _, C⟩ := uniform_submersion_chart hd hq hz hs
  obtain ⟨_, _, C'⟩ := uniform_submersion_chart hd' hq' hz' hs'
  exact P.smooth_iff_in_charts A A' C C'

end PlaqueIntertwining

end SmoothDynamics.RankOne
