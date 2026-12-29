import TheoremBBridge.ExampleStableProduct
import TheoremBBridge.ExampleHaarGraphs
import TheoremBBridge.ExampleHaarPartition

/-!
# Conditional length and ambient mass

An atom has bounded expanding parameters. Injectivity on that bounded
segment keeps all parameters of absolute value at least one outside a
small ball about its origin. Thus in small graph balls the conditional
law is bounded by the length used in the stable area estimate, divided
by the length of the atom.
-/

open Filter Set MeasureTheory Metric
open scoped ENNReal Topology
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open InvariantGraphs.ExampleCat.LeafLength
open SmoothDynamics.ConditionalPlaques RenormalisationCLT.Pesin

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane}

private theorem small_parameter (x : X) (B : ℝ) :
    ∃ δ > (0 : ℝ), ∀ u : ℝ, |u| ≤ B → dist (E u x) x < δ → |u| < 1 := by
  let D := Icc (-B) B ∩ {u : ℝ | 1 ≤ |u|}
  have hD : IsCompact D := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  let J := (fun u => E u x) '' D
  have hJ : IsCompact J := hD.image (continuous_orbit x)
  have hx : x ∈ Jᶜ := by
    rintro ⟨u,⟨_,hu⟩,he⟩
    have hz : u = 0 := injective_E x (he.trans (E_zero x).symm)
    change 1 ≤ |u| at hu
    norm_num [hz] at hu
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hJ.isClosed.isOpen_compl.mem_nhds hx)
  refine ⟨δ,hδ,fun u hu hv => ?_⟩
  by_contra! hh
  exact hd (mem_ball.mpr hv) ⟨u,⟨abs_le.mp hu,hh⟩,rfl⟩

/-- Multiplying the conditional mass by the radius gives a lower bound
for the mass of a fixed enlargement, up to a point-dependent constant. -/
theorem stable_transfer (h : GraphProperties F (sectionMap i c) a b c) (hc : 1 < c)
    {t : ℝ} (ht : 0 < t) (hl : t < Real.log lam)
    {P : MeasurablePartition X} (p : FastAtoms haar T t P) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x ∂haar, ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      r * (law haar P.index x).real
        (sectionMap i c ⁻¹' closedBall (sectionMap i c x) r) ≤
      A * (haar.map (sectionMap i c)).real (closedBall (sectionMap i c x) (C*r)) := by
  obtain ⟨K,C,hK,hC,hprod⟩ := stable_product h hc
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  filter_upwards [p.outer,atom_length ht hl p,atom_law ht hl p] with x hx hlen hlaw
  obtain ⟨R,hR⟩ := hx
  obtain ⟨B,hB⟩ := tube_parameters ht R
  obtain ⟨δ,hδ,hsmall⟩ := small_parameter x B
  have hp := ENNReal.toReal_pos hlen.1.ne' hlen.2
  refine ⟨(len P.index x).toReal⁻¹ * K,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hδ)] with r hr
  obtain ⟨hr₁,hrδ⟩ := lt_min_iff.mp hr.2
  let U := sectionMap i c ⁻¹' closedBall (sectionMap i c x) r
  let D := {u : ℝ | |u| < 1 ∧ dist (sectionMap i c (E u x)) (sectionMap i c x) ≤ r}
  have hsub : window P.index x U ⊆ D := by
    intro u hu
    obtain ⟨v,hv,hb⟩ := hB x (E u x) (hR hu.2)
    have hub : |u| ≤ B := by rw [← injective_E x hv]; exact hb
    have hd : dist (sectionMap i c (E u x)) (sectionMap i c x) ≤ r := hu.1
    have hd' : dist (E u x) x ≤ r := (le_max_left _ _).trans hd
    exact ⟨hsmall u hub (hd'.trans_lt hrδ),hd⟩
  have hfin : volume D ≠ ∞ := by
    refine ne_top_of_le_ne_top (show volume (Icc (-1:ℝ) 1) < ∞ from
      isCompact_Icc.measure_lt_top).ne (measure_mono fun u hu => ?_)
    exact abs_le.mp hu.1.le
  have hcond : (law haar P.index x).real U ≤ (len P.index x).toReal⁻¹ * volume.real D := by
    have hm : MeasurableSet U := h.continuous.measurable measurableSet_closedBall
    rw [hlaw,measureReal_def,normalized_apply,slice_apply x hm,ENNReal.toReal_mul,
      ENNReal.toReal_inv]
    exact mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin) (inv_nonneg.mpr hp.le)
  refine (mul_le_mul_of_nonneg_left hcond hr.1.le).trans ?_
  rw [mul_left_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hp.le)
  rw [measureReal_def (μ := haar.map _),Measure.map_apply h.continuous.measurable
    measurableSet_closedBall]
  exact hprod x r hr.1 hr₁.le

end
end LedrappierYoung.CatModel
