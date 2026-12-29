import PesinBridge.LiftEntropy
import PesinBridge.Germ

/-!
# Subordination of the lifted partition on the graph

The label on the ambient space is obtained by composing the lifted base
label with the projection. Its atoms on one conull Borel set are contained
in fast leaves and contain a relative neighborhood in the leaf topology.
-/

open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold NNReal
open RenormalisationCLT.Pesin

namespace InvariantGraphs

/-- Subordination modulo a null set. Both inclusions refer to the same
conull Borel set, with the tube radius allowed to depend on the center. -/
def SubordinateMod {N B : Type*} [MetricSpace N] [MeasurableSpace N]
    (ν : Measure N) (F : N ≃ N) (t : ℝ) (c : N → B) : Prop :=
  ∃ S : Set N, MeasurableSet S ∧ (∀ᵐ z ∂ν, z ∈ S) ∧ ∀ᵐ z ∂ν,
    (∀ w ∈ S, c w = c z → w ∈ FastLeaf F t z) ∧
    ∃ r : ℝ, 0 < r ∧ Tube F t r z ∩ S ⊆ {w | c w = c z}

/-- A Lipschitz factor projects sufficiently small backward tubes
into any prescribed backward tube at the same rate. -/
theorem exists_tube_mapsTo_of_factor {M N : Type*} [MetricSpace M] [MetricSpace N]
    {proj : N → M} {f : M ≃ M} {F : N ≃ N} {K : ℝ≥0}
    (hLip : LipschitzWith K proj) (hfac : Function.Semiconj proj F f)
    (z : N) (t : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ MapsTo proj (Tube F t r z) (Tube f t R (proj z)) := by
  have hi : Function.Semiconj proj F.symm f.symm :=
    hfac.inverses_right F.apply_symm_apply f.left_inv
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 < r ∧ (K : ℝ) * r < R := by
    have h : ∀ᶠ r : ℝ in 𝓝 0, (K : ℝ) * r < R :=
      (continuousAt_const.mul continuousAt_id).eventually_lt_const (by simpa using hR)
    have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    exact (hpos.and (h.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨r, hr, fun w hw i => ?_⟩
  rw [← hi.iterate_right i z, ← hi.iterate_right i w]
  exact (hLip.dist_le_mul _ _).trans ((mul_le_mul_of_nonneg_left (hw i) K.coe_nonneg).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hr'.le (Real.exp_pos _).le))

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

variable {M N Y B : Type} [MetricSpace M] [MetricSpace N]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  [MeasurableSpace Y] [MeasurableSpace B] {μ : Measure M}
  {a : M → Y} {b : M → B} {f : M ≃ M} {F : N ≃ N} {t : ℝ}
  {φ : M → N} {proj : N → M} {K : ℝ≥0}
  {d : ℕ} [ChartedSpace E(d) N] [IsManifold I(d) ∞ N]
  [RiemannianBundle (fun y : N => TangentSpace I(d) y)] {β : ℝ}

/-- The lift of a base partition containing local tubes is subordinate
to the fast leaves upstairs for the graph measure. -/
theorem FastRefinement.graph_subordinate (h : FastRefinement μ f F t φ a b)
    (hLip : LipschitzWith K proj) (hc : Continuous φ) (hid : Function.LeftInverse proj φ)
    (hfac : Function.Semiconj proj F f)
    (hinner : ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ Tube f t r x ⊆ {y | a y = a x})
    (hgeom : ∀ᵐ x ∂μ, ∃ P : ImmersedLeaf I(d) N β, FastDisk I(d) F t (φ x) P) :
    SubordinateMod (μ.map φ) F t (b ∘ proj) := by
  have hrange : IsClosed (range φ) := by
    have he : range φ = {z | φ (proj z) = z} := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact congrArg φ (hid x)
      · exact fun hz => ⟨proj z, hz⟩
    rw [he]
    exact isClosed_eq (hc.comp hLip.continuous) continuous_id
  have hemb := MeasurableEmbedding.of_measurable_inverse hc.measurable hrange.measurableSet
    hLip.continuous.measurable hid
  obtain ⟨Z, hz, hZ⟩ := h.atoms
  obtain ⟨D, hD, hm, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hz)
  have hsub : Dᶜ ⊆ Z := fun _ hx => Classical.byContradiction fun hn => hx (hD hn)
  refine ⟨φ '' Dᶜ, hemb.measurableSet_image' hm.compl, hemb.ae_map_iff.mpr ?_,
    hemb.ae_map_iff.mpr ?_⟩
  · have hfull : ∀ᵐ x ∂μ, x ∈ Dᶜ := by
      simpa only [ae_iff, mem_compl_iff, not_not, ofPred_mem_eq] using hnull
    exact hfull.mono fun x hx => mem_image_of_mem φ hx
  filter_upwards [hz, hinner, hgeom] with x hx hbase hfast
  constructor
  · rintro _ ⟨y, hy, rfl⟩ he
    rw [Function.comp_apply, Function.comp_apply, hid y, hid x] at he
    exact ((hZ x hx y (hsub hy)).mp he).2
  obtain ⟨P, hP⟩ := hfast
  have htube : ContainsTube F t (FastLeaf F t (φ x)) (φ x) := by
    rw [hP.containsTube_iff, hP.leaf]
    exact .of_forall fun u => mem_range_self u
  obtain ⟨R, hR, hleaf⟩ := htube
  obtain ⟨s, hs, ha⟩ := hbase
  obtain ⟨r, hr, hproj⟩ := exists_tube_mapsTo_of_factor hLip hfac (φ x) t hs
  rw [hid x] at hproj
  refine ⟨min R r, lt_min hR hr, ?_⟩
  rintro _ ⟨hw, y, hy, rfl⟩
  have hw' : φ y ∈ Tube F t R (φ x) := fun i =>
    (hw i).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le)
  have hw'' : φ y ∈ Tube F t r (φ x) := fun i =>
    (hw i).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le)
  have hy' := hproj hw''
  rw [hid y] at hy'
  change b (proj (φ y)) = b (proj (φ x))
  rw [hid y, hid x]
  exact (hZ x hx y (hsub hy)).mpr ⟨ha hy', hleaf hw'⟩

end InvariantGraphs
