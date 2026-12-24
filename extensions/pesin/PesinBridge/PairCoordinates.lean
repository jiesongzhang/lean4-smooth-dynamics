import PesinBridge.CollarPatch
import PesinBridge.FastArea

/-!
# Coordinating the tangent spaces at a pair of points

Near the first point both derivatives are read in one fixed chart.
At large separation each point uses its own chart. No regularity of
the assignment across the cutoff radius is needed.
-/

open Set Metric MeasureTheory Bundle Manifold Filter Topology
open scoped ContDiff Manifold NNReal
open RenormalisationCLT.Pesin RenormalisationCLT.Pesin.Maldonado
open RenormalisationCLT.PesinUnstable.Charts

noncomputable section

namespace InvariantGraphs

local notation "I(" d ")" => 𝓘(ℝ, Eu d)

variable {k : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (Eu k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I(k) x)]
    [MeasurableSpace M] {μ : Measure M} {α : ℝ}

structure PairAtlas (C : CollaredTangentAtlas I(k) μ) where
  idx : M → M → Fin C.N
  r : ℝ
  L : ℝ
  pos : 0 < r
  lip : 0 ≤ L
  mem : ∀ x y, y ∈ closedBall (C.centre (idx x y)) (C.outer (idx x y))
  same : ∀ x y, dist x y < r → idx x y = idx x x
  bound : ∀ x y, dist x y < r →
    dist (extChartAt I(k) (C.centre (idx x x)) x) (extChartAt I(k) (C.centre (idx x x)) y) ≤
      L * dist x y

namespace PairAtlas

variable {C : CollaredTangentAtlas I(k) μ} (A : PairAtlas C)

def c (x y : M) := C.centre (A.idx x y)

def J (f : M → M) (x y : M) : Eu k →L[ℝ] Eu k :=
  fderiv ℝ (chartRep I(k) f (A.c x y) (A.c (f x) (f y))) (extChartAt I(k) (A.c x y) y)

theorem source (x y : M) : y ∈ (extChartAt I(k) (A.c x y)).source :=
  C.closedBall_subset_source _ (A.mem x y)

theorem locally_same (x : M) : ∀ᶠ y in 𝓝 x, A.c x y = A.c x x := by
  filter_upwards [ball_mem_nhds x A.pos] with y hy
  exact congrArg C.centre (A.same x y (by rw [dist_comm]; exact hy))

theorem nonempty [Nonempty M] [CompactSpace M] [IsRiemannianManifold I(k) M]
    (C : CollaredTangentAtlas I(k) μ) : Nonempty (PairAtlas C) := by
  classical
  have : Nonempty (Fin C.N) := ⟨C.pick (Classical.arbitrary M)⟩
  choose s P Q hinner houter hpatch using C.exists_collar_patch
  let r := Finset.univ.inf' Finset.univ_nonempty (fun i => s i - C.inner i)
  have hr : 0 < r := by
    unfold r
    rw [Finset.lt_inf'_iff]
    exact fun i _ => sub_pos.mpr (hinner i)
  let L := Finset.univ.sup' Finset.univ_nonempty (fun i => (P i : ℝ))
  have hL (i) : (P i : ℝ) ≤ L := Finset.le_sup' (fun j => (P j : ℝ)) (Finset.mem_univ i)
  have hc (x y : M) (hy : dist x y < r) :
      y ∈ closedBall (C.centre (C.pick x)) (s (C.pick x)) := by
    have h := Finset.inf'_le (fun i => s i - C.inner i) (Finset.mem_univ (C.pick x))
    have hx := mem_ball.mp (C.pick_mem x)
    refine mem_closedBall.mpr ((dist_triangle _ x _).trans ?_)
    rw [dist_comm y]
    exact (add_le_add (hy.le.trans h) hx.le).trans_eq (sub_add_cancel _ _)
  let i (x y : M) := if dist x y < r then C.pick x else C.pick y
  have hs (x : M) : i x x = C.pick x := by simp [i]
  refine ⟨⟨i, r, L, hr, (P (Classical.arbitrary _)).coe_nonneg.trans (hL _), ?_, ?_, ?_⟩⟩
  · intro x y
    dsimp [i]
    split
    · exact closedBall_subset_closedBall (houter _).le (hc x y ‹_›)
    · exact closedBall_subset_closedBall (C.inner_lt_outer _).le (ball_subset_closedBall (C.pick_mem y))
  · intro x y hy
    rw [hs]
    exact ite_eq_left hy
  · intro x y hy
    rw [hs]
    exact ((hpatch _).2.1.dist_le_mul _ (hc x x (by simpa)) _ (hc x y hy)).trans
      (mul_le_mul_of_nonneg_right (hL _) dist_nonneg)

end PairAtlas
end InvariantGraphs
