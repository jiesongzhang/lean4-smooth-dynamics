import RenormalisationCLT.Pesin.Defs.SRB
import PesinBridge.TubeBlock
import PesinBridge.Backwards
import PesinBridge.TubeLabel

/-!
# Increasing measurable partitions from fast disks

Encode the past of a measurable observation by a countable generating
family. A backward visit to a block where the observation has bounded
fibers controls the tail of every orbit in the same past atom. Compactness
controls the finite initial segment.
-/

open Filter MeasureTheory MeasurableSpace Set Bundle Manifold
open scoped ContDiff
open SmoothDynamics.Subordinate RenormalisationCLT.Pesin

namespace InvariantGraphs

/-- Represent a standard Borel label by a measurable partition, preserving
its fibers and the sigma algebra it generates pointwise. -/
theorem exists_partition_index {X Y : Type*} [MeasurableSpace X] [mY : MeasurableSpace Y]
    [StandardBorelSpace Y] {a : X → Y} (ha : Measurable a) :
    ∃ P : MeasurablePartition X, MeasurableSpace.pi.comap P.index = mY.comap a ∧
      ∀ x : X, {y | P.index y = P.index x} = {y | a y = a x} := by
  obtain ⟨e, he, hj⟩ := measurable_injection_nat_bool_of_countablySeparated Y
  let P : MeasurablePartition X :=
    ⟨fun n => {x | e (a x) n = true}, fun n =>
      ((measurable_pi_apply n).comp (he.comp ha)) (measurableSet_singleton true)⟩
  have hp : P.index = e ∘ a := by
    funext x n
    exact Bool.decide_eq_true
  refine ⟨P, ?_, ?_⟩
  · rw [hp, ← MeasurableSpace.comap_comp, (he.measurableEmbedding hj).comap_eq]
  · intro x
    ext y
    simp only [hp, Function.comp_apply, mem_ofPred_eq, hj.eq_iff]

variable {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ X} {t R : ℝ}

/-- The radius lost in bringing a backward tube to the present is
bounded uniformly in the point, once the return time has been fixed. -/
theorem tube_of_backward_visit (ht : 0 < t) {x y : X} {n : ℕ}
    (hy : f.symm^[n] y ∈ Tube f t R (f.symm^[n] x)) :
    y ∈ Tube f t (max (Metric.diam (univ : Set X)) R * Real.exp (t * n)) x := by
  intro i
  rw [mul_assoc, ← Real.exp_add]
  rcases le_total i n with h | h
  · have he : 1 ≤ Real.exp (t * n + -t * i) := by
      rw [Real.one_le_exp_iff, neg_mul, ← sub_eq_add_neg, ← mul_sub]
      exact mul_nonneg ht.le (sub_nonneg.mpr (Nat.cast_le.mpr h))
    exact (Metric.dist_le_diam_of_mem isCompact_univ.isBounded
      (mem_univ _) (mem_univ _)).trans ((le_max_left _ _).trans
        (le_mul_of_one_le_right (Metric.diam_nonneg.trans (le_max_left _ _)) he))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm n j, Function.iterate_add_apply, Function.iterate_add_apply, Nat.cast_add,
      show t * n + -t * ((j : ℝ) + n) = -t * j by ring]
    exact (hy j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Passing to the full past of a label keeps the inner tubes and extends
the outer tube bound on a positive block to almost every center. -/
theorem exists_fast_partition_of_label {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    {c : X → Y} {D : Set X} (he : Ergodic f μ) (hi : Continuous f.symm) (ht : 0 < t)
    (hc : Measurable c) (hD : MeasurableSet D) (hpos : 0 < μ D)
    (hinner : ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ Tube f t r x ⊆ {y | past f c y = past f c x})
    (houter : ∀ x ∈ D, {y | c y = c x} ⊆ Tube f t R x) :
    ∃ P : MeasurablePartition X,
      MeasurableSpace.pi.comap P.index ≤ (MeasurableSpace.pi.comap P.index).comap f ∧
      (∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ Tube f t r x ⊆ {y | P.index y = P.index x}) ∧
      (∀ᵐ x ∂μ, ∃ r : ℝ, {y | P.index y = P.index x} ⊆ Tube f t r x) ∧
      ∀ x ∈ D, {y | P.index y = P.index x} ⊆ Tube f t R x := by
  obtain ⟨P, hP, hcode⟩ := exists_partition_index (measurable_past hi.measurable hc)
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · rw [hP]
    exact increasing f c
  · filter_upwards [hinner] with x hx
    rwa [hcode]
  · filter_upwards [ae_frequently_backward_mem he hi.measurable hD hpos.ne'] with x hx
    obtain ⟨n, hn⟩ := hx.exists
    rw [hcode]
    refine ⟨max (Metric.diam (univ : Set X)) R * Real.exp (t * n), ?_⟩
    intro y hy
    exact tube_of_backward_visit ht (houter _ hn
      (show f.symm^[n] y ∈ {z | c z = c (f.symm^[n] x)} from
        congrFun (show past f c y = past f c x from hy) n))
  · intro x hx
    rw [hcode]
    exact fun y hy => houter x hx (congrFun (show past f c y = past f c x from hy) 0)

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

/-- Fast disks at almost every center supply an increasing partition.
Each typical atom contains a small tube and is contained in a larger one,
with a uniform outer bound on a positive-measure block. -/
theorem exists_fast_partition {d : ℕ} [ChartedSpace E(d) X] [IsManifold I(d) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace I(d) x)] {α : ℝ}
    (he : Ergodic f μ) (hc : Continuous f) (hi : Continuous f.symm) (ht : 0 < t)
    (hg : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(d) X α, FastDisk I(d) f t x L) :
    ∃ P : MeasurablePartition X,
      MeasurableSpace.pi.comap P.index ≤ (MeasurableSpace.pi.comap P.index).comap f ∧
      (∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ Tube f t r x ⊆ {y | P.index y = P.index x}) ∧
      (∀ᵐ x ∂μ, ∃ R : ℝ, {y | P.index y = P.index x} ⊆ Tube f t R x) ∧
      ∃ (R : ℝ) (D : Set X), MeasurableSet D ∧ 0 < μ D ∧
        ∀ x ∈ D, {y | P.index y = P.index x} ⊆ Tube f t R x := by
  obtain ⟨R, D, hR, hD, hpos, hblock⟩ := exists_tube_block hi hg
  have hb : MeasurePreserving f.symm μ μ :=
    MeasurePreserving.symm (⟨f, hc.measurable, hi.measurable⟩ : X ≃ᵐ X) he.toMeasurePreserving
  obtain ⟨c, hm, hinner, houter⟩ := exists_tube_label hb hi hD ht hR hblock
  obtain ⟨P, hinc, hin, hout, hbound⟩ :=
    exists_fast_partition_of_label he hi ht hm hD.measurableSet hpos hinner houter
  exact ⟨P, hinc, hin, hout, 4 * R, D, hD.measurableSet, hpos, hbound⟩

end InvariantGraphs
