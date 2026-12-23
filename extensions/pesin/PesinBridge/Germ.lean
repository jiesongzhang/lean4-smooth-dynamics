import PesinBridge.TubeLocal
import PesinBridge.TubeMeasurable

/-!
# Measurable containment of a fast leaf germ

A closed set contains a neighborhood along the local fast leaf exactly
when it contains some positive backward tube. Testing rational radii makes
the condition measurable without choosing leaf coordinates measurably.
-/

open Filter Topology Set Bundle Manifold
open scoped ContDiff
open RenormalisationCLT.Pesin

namespace InvariantGraphs

variable {X : Type*} [MetricSpace X] {T : X ≃ X} {t : ℝ} {K : Set X} {x : X}

/-- Some backward tube of positive radius lies in the prescribed set. -/
def ContainsTube (T : X ≃ X) (t : ℝ) (K : Set X) (x : X) : Prop :=
  ∃ R : ℝ, 0 < R ∧ Tube T t R x ⊆ K

theorem containsTube_iff_rat :
    ContainsTube T t K x ↔ ∃ R : ℚ, 0 < (R : ℝ) ∧ Tube T t R x ⊆ K := by
  constructor
  · rintro ⟨R, hR, hK⟩
    obtain ⟨r, hr, hlt⟩ := exists_rat_btwn hR
    refine ⟨r, hr, fun _ hy => hK (fun i => ?_)⟩
    exact (hy i).trans (mul_le_mul_of_nonneg_right hlt.le (Real.exp_pos _).le)
  · rintro ⟨R, hR, hK⟩
    exact ⟨R, hR, hK⟩

theorem isGδ_tube_subset [CompactSpace X]
    (hT : Continuous T.symm) (t R : ℝ) (hK : IsClosed K) :
    IsGδ {z | Tube T t R z ⊆ K} := by
  have hc : IsClosed {p : X × X | p.2 ∈ K} := hK.preimage continuous_snd
  convert isGδ_fiber_subset (isClosed_tube hT t R) hc.isGδ using 1
  ext z
  exact ⟨fun h _ hy => h hy, fun h y hy => h y hy⟩

theorem measurableSet_tube_subset [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (hT : Continuous T.symm) (t R : ℝ) (hK : IsClosed K) :
    MeasurableSet {z | Tube T t R z ⊆ K} :=
  (isGδ_tube_subset hT t R hK).measurableSet

theorem measurableSet_containsTube [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (hT : Continuous T.symm) (t : ℝ) (hK : IsClosed K) :
    MeasurableSet {z | ContainsTube T t K z} := by
  have he : {z | ContainsTube T t K z} =
      ⋃ R : ℚ, ⋃ (_ : 0 < (R : ℝ)), {z | Tube T t R z ⊆ K} := by
    ext z
    simp only [mem_ofPred_eq, containsTube_iff_rat, mem_iUnion, exists_prop]
  rw [he]
  exact MeasurableSet.iUnion fun R =>
    MeasurableSet.iUnion fun _ => measurableSet_tube_subset hT t R hK

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

/-- The tube criterion tests the actual leaf topology, including at a
center close to other branches of the same immersed leaf. -/
theorem FastDisk.containsTube_iff {d : ℕ} [ChartedSpace E(d) X] [IsManifold I(d) ∞ X]
    [RiemannianBundle (fun y : X => TangentSpace I(d) y)] {β : ℝ}
    {P : ImmersedLeaf I(d) X β} (hP : FastDisk I(d) T t x P) (K : Set X) :
    ContainsTube T t K x ↔ ∀ᶠ u in 𝓝 0, P.param u ∈ K := by
  obtain ⟨_, h, _⟩ := hP.control
  have hc : P.param 0 = x := hP.center
  rw [← hc]
  constructor
  · rintro ⟨R, hR, hK⟩
    filter_upwards [tube_preimage_mem_of_leafControl h hR] with u hu
    exact hK hu
  · intro hs
    obtain ⟨R, hR, hsub⟩ := tube_subset_image_of_leafControl h (s := P.param ⁻¹' K) hs
    obtain ⟨r, hr, hlt⟩ := exists_between hR
    exact ⟨r, hr, (hsub r hr hlt).trans (image_preimage_subset _ _)⟩

end InvariantGraphs
