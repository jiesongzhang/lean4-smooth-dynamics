import TheoremBBridge.ExampleHaarTracking
import TheoremBBridge.ExampleHaarSupport

/-!
# Positive conditional mass of failure of tracking

The scalar separation estimate supplies a parameter in every short
segment where the limiting difference is nonzero. By continuity this
holds on a nonempty open interval, which has positive conditional mass
inside an atom containing that segment.
-/

open Filter Real Set MeasureTheory
open scoped Topology ENNReal
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open InvariantGraphs.ExampleCat.LeafLength
open RenormalisationCLT.Pesin SmoothDynamics.ConditionalPlaques

namespace LedrappierYoung.CatModel
noncomputable section
attribute [local irreducible] InvariantGraphs.ExampleCat.defect

variable {a b c t : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane}
    {P : MeasurablePartition X}

theorem nonzero_defect_near (hc : 1 < c) (hl : c < lam) (x : X) {r : ℝ} (hr : 0 < r) :
    ∃ u : ℝ, |u| < r ∧ defect c x (E u x) ≠ 0 := by
  obtain ⟨δ,hδ,hsep⟩ := scalar_backward_separation hc hl T_E (invariant_height hc)
    lip pi_pos.le (uniform_witness hc hl) r hr
  obtain ⟨u,hu,h⟩ := hsep x
  refine ⟨u,hu,abs_pos.mp (hδ.trans_le ?_)⟩
  apply ge_of_tendsto' (gap_limit hc hl x u).abs
  intro n
  have hn := h n
  have hp := pow_pos (zero_lt_one.trans hc) n
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀' hp] at hn
  rw [scaledGap,abs_mul,abs_of_pos hp]
  exact hn

theorem defect_mass (hc : 1 < c) (hl : c < lam)
    (ht : 0 < t) (hu : t < log lam) (hP : FastAtoms haar T t P) :
    ∀ᵐ x ∂haar, 0 < law haar P.index x {y | defect c x y ≠ 0} := by
  filter_upwards [hP.inner,atom_length ht hu hP,atom_law ht hu hP] with x hx hz he
  obtain ⟨r,hr,hin⟩ := hx
  obtain ⟨u,hu',hδ⟩ := nonzero_defect_near hc hl x (lt_min one_pos hr)
  have hm : MeasurableSet {y | defect c x y ≠ 0} := by
    have hd : Measurable (defect c x) := (measurable_defect hc).comp
      (show Measurable (fun y : X => (x,y)) from measurable_const.prodMk measurable_id)
    exact (measurableSet_eq_fun hd measurable_const).compl
  rw [he,normalized_apply,slice_apply x hm]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hz.2)
    ((volume : Measure ℝ).measure_pos_of_mem_nhds (x := u) ?_).ne'
  have hc' : ContinuousAt (fun v => defect c x (E v x)) u :=
    (continuousOn_line_defect hc hl x).continuousAt
      (isOpen_Ioo.mem_nhds (abs_lt.mp (lt_min_iff.mp hu').1))
  have hd := (continuous_abs.tendsto u).eventually (gt_mem_nhds hu')
  filter_upwards [hd,hc'.eventually_ne hδ] with v hv hv'
  obtain ⟨hv₁,hv₂⟩ := lt_min_iff.mp hv
  exact ⟨hv',hin (line_tube hu hv₁.le (by linarith) x)⟩

/-- Agreement of almost every lifted pair in the conditional laws has
the same threshold as agreement on whole expanding lines. -/
theorem conditional_threshold (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (ht : 0 < t) (hu : t < log lam)
    (hP : FastAtoms haar T t P) :
    (∀ᵐ x ∂haar, ∀ᵐ y ∂law haar P.index x,
      sectionMap i c y ∈ FastLeaf F.toEquiv t (sectionMap i c x)) ↔ t < log c := by
  constructor
  · intro hf
    by_contra! hge
    obtain ⟨x,hx,hpos⟩ := (hf.and (defect_mass hc hl ht hu hP)).exists
    have hz : ∀ᵐ y ∂law haar P.index x, defect c x y = 0 :=
      hx.mono fun _ hy => defect_zero_of_fast h hc hge hy
    exact hpos.ne' (ae_iff.mp hz)
  · intro hlt
    have hh := hP.leaf (ae_of_all _ (tube_fast ht hu))
    filter_upwards [hh,ae_same_label (μ := haar) P.measurable_index] with x hx hs
    filter_upwards [hs] with y hy
    exact (fast_threshold h ht.le hu x).mpr hlt ⟨y,hx y hy,rfl⟩

end
end LedrappierYoung.CatModel
