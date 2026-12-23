module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Iterate

@[expose] public section

/-!
# From plaques to entire leaves (Section 4.3)

The hypotheses separate the local inverse on a good block, recurrence of the center,
and backward entry of individual points into the two kinds of plaques. Neither a point
on the leaf nor its projection has to be a recurrent or regular center. The regularity
statement is parametric in the local property preserved by change of leaf coordinates.
-/

namespace InvariantGraphs

/-- Invertible dynamics with an invariant section. The base and lifted leaves are
`W x` and `V (Φ x)`. Both families of plaques `U x` and `D x` are indexed by base points. -/
structure LeafSystem (M N : Type*) where
  f : M ≃ M
  F : N ≃ N
  π : N → M
  Φ : M → N
  proj : ∀ z, π (F z) = f (π z)
  sect : ∀ x, π (Φ x) = x
  lift : ∀ x, Φ (f x) = F (Φ x)
  W : M → Set M
  V : N → Set N
  W_forward : ∀ x y, y ∈ W x → f y ∈ W (f x)
  V_forward : ∀ z w, w ∈ V z → F w ∈ V (F z)
  K : Set M
  U : M → Set M
  D : M → Set N

namespace LeafSystem

variable {M N : Type*} (S : LeafSystem M N)

/-- The set-theoretic content of (4.3) on a good block. The inverse is forced
by containment in the graph together with the section identity. -/
structure LocalInverse : Prop where
  base : ∀ u ∈ S.K, S.U u ⊆ S.W u
  lifted : ∀ u ∈ S.K, S.D u ⊆ S.V (S.Φ u)
  graph : ∀ u ∈ S.K, S.D u ⊆ Set.range S.Φ
  onto : ∀ u ∈ S.K, S.π '' S.D u = S.U u

/-- The center has arbitrarily late backward returns to the good block. -/
def Returns (x : M) : Prop :=
  ∀ k : ℕ, ∃ n ≥ k, S.f.symm^[n] x ∈ S.K

/-- The Pesin input at a fixed center. Each point may have its own entry time.
Only times at which the center returns to the block are used. -/
structure PlaquesAt (x : M) : Prop where
  base : ∀ y ∈ S.W x, ∃ k : ℕ, ∀ n ≥ k, S.f.symm^[n] x ∈ S.K →
    S.f.symm^[n] y ∈ S.U (S.f.symm^[n] x)
  lifted : ∀ w ∈ S.V (S.Φ x), ∃ k : ℕ, ∀ n ≥ k, S.f.symm^[n] x ∈ S.K →
    S.F.symm^[n] w ∈ S.D (S.f.symm^[n] x)

/-- Forward propagation of a relation from one common backward time. -/
private theorem push_relation {X Y : Type*} (f : X ≃ X) (g : Y ≃ Y)
    (R : X → Y → Prop) (step : ∀ u v, R u v → R (f u) (g v))
    (x : X) (y : Y) (n : ℕ) (h : R (f.symm^[n] x) (g.symm^[n] y)) : R x y := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    simpa only [Equiv.apply_symm_apply] using step _ _ h

variable {x : M}

/-- Every point in the lifted disk is recovered from its projection. -/
theorem local_projection (hlocal : S.LocalInverse) {u : M} (hu : u ∈ S.K)
    {w : N} (hw : w ∈ S.D u) : S.π w ∈ S.U u ∧ S.Φ (S.π w) = w := by
  constructor
  · rw [← hlocal.onto u hu]
    exact ⟨w, hw, rfl⟩
  · obtain ⟨v, rfl⟩ := hlocal.graph u hu hw
    rw [S.sect]

/-- The section actually takes the whole base disk into the lifted disk. -/
theorem local_lift (hlocal : S.LocalInverse) {u : M} (hu : u ∈ S.K)
    {v : M} (hv : v ∈ S.U u) : S.Φ v ∈ S.D u := by
  rw [← hlocal.onto u hu] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rw [(S.local_projection hlocal hu hw).2]
  exact hw

/-- Choose a return after the base point has entered the local regime. -/
theorem base_return (hx : S.Returns x) (hp : S.PlaquesAt x) {y : M} (hy : y ∈ S.W x) :
    ∃ n : ℕ, S.f.symm^[n] x ∈ S.K ∧ S.f.symm^[n] y ∈ S.U (S.f.symm^[n] x) := by
  obtain ⟨k, hk⟩ := hp.base y hy
  obtain ⟨n, hn, hu⟩ := hx k
  exact ⟨n, hu, hk n hn hu⟩

/-- Forward inclusion of (1.3), proved at a return chosen separately for each `y`. -/
theorem lift_mem_leaf (hlocal : S.LocalInverse) (hx : S.Returns x) (hp : S.PlaquesAt x)
    {y : M} (hy : y ∈ S.W x) : S.Φ y ∈ S.V (S.Φ x) := by
  obtain ⟨n, hu, hv⟩ := S.base_return hx hp hy
  refine push_relation S.f S.f (fun u v => S.Φ v ∈ S.V (S.Φ u)) ?_ x y n ?_
  · intro u v h
    rw [S.lift, S.lift]
    exact S.V_forward _ _ h
  · exact hlocal.lifted _ hu (S.local_lift hlocal hu hv)

/-- Return a lifted point to a disk in the graph, then push its two properties
forward together. This gives both its base membership and its identification. -/
theorem project_mem_leaf (hlocal : S.LocalInverse) (hx : S.Returns x) (hp : S.PlaquesAt x)
    {w : N} (hw : w ∈ S.V (S.Φ x)) : S.π w ∈ S.W x ∧ S.Φ (S.π w) = w := by
  obtain ⟨k, hk⟩ := hp.lifted w hw
  obtain ⟨n, hn, hu⟩ := hx k
  refine push_relation S.f S.F (fun u z => S.π z ∈ S.W u ∧ S.Φ (S.π z) = z) ?_ x w n ?_
  · intro u z h
    rw [S.proj, S.lift, h.2]
    exact ⟨S.W_forward _ _ h.1, rfl⟩
  · obtain ⟨hv, he⟩ := S.local_projection hlocal hu (hk n hn hu)
    exact ⟨hlocal.base _ hu hv, he⟩

/-- Equation (1.3) at every center satisfying the two recurrence/entry inputs. -/
theorem entire_leaf_eq (hlocal : S.LocalInverse) (hx : S.Returns x) (hp : S.PlaquesAt x) :
    S.Φ '' S.W x = S.V (S.Φ x) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact S.lift_mem_leaf hlocal hx hp hy
  · intro w hw
    obtain ⟨hπ, he⟩ := S.project_mem_leaf hlocal hx hp hw
    exact ⟨S.π w, hπ, he⟩

/-- The induced equivalence of full leaves has inverse given by the projection. -/
def leafEquiv (hlocal : S.LocalInverse) (hx : S.Returns x) (hp : S.PlaquesAt x) :
    S.W x ≃ S.V (S.Φ x) where
  toFun y := ⟨S.Φ y, S.lift_mem_leaf hlocal hx hp y.property⟩
  invFun w := ⟨S.π w, (S.project_mem_leaf hlocal hx hp w.property).1⟩
  left_inv y := Subtype.ext (S.sect y.val)
  right_inv w := Subtype.ext (S.project_mem_leaf hlocal hx hp w.property).2

/-- A local regularity predicate `R u g v` means that `g` is regular in the leaf
coordinates centered at `u`, near the point `v`. The analytic change-of-coordinates
rule is an input. It suffices to supply the rule for one step of the dynamics. -/
theorem regular_on_leaf (R : M → (M → N) → M → Prop)
    (hlocal : ∀ u ∈ S.K, ∀ v ∈ S.U u, R u S.Φ v)
    (hpush : ∀ u g v, R u g v → R (S.f u) (S.F ∘ g ∘ S.f.symm) (S.f v))
    (hx : S.Returns x) (hp : S.PlaquesAt x) : ∀ y ∈ S.W x, R x S.Φ y := by
  intro y hy
  obtain ⟨n, hu, hv⟩ := S.base_return hx hp hy
  refine push_relation S.f S.f (fun u v => R u S.Φ v) ?_ x y n (hlocal _ hu _ hv)
  intro u v h
  have he : S.F ∘ S.Φ ∘ S.f.symm = S.Φ := by
    funext z
    simp only [Function.comp_apply, ← S.lift, Equiv.apply_symm_apply]
  have hr := hpush u S.Φ v h
  rw [he] at hr
  exact hr

section Contraction

open Filter
open scoped Topology ENNReal

/-- The section intertwines all backward iterates, in particular the centers
at which the two intrinsic radii are compared. -/
theorem backward_lift (n : ℕ) (u : M) :
    S.Φ (S.f.symm^[n] u) = S.F.symm^[n] (S.Φ u) := by
  have h : Function.Semiconj S.Φ S.f.symm S.F.symm := by
    intro v
    apply S.F.injective
    rw [← S.lift, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact h.iterate_right n u

/-- Distances can take the value infinity off the leaf. An intrinsic ball of
one common positive radius fits in each disk of the block. -/
def UniformDisks (dW : M → M → ℝ≥0∞) (dV : N → N → ℝ≥0∞) : Prop :=
  ∃ r : ℝ≥0∞, 0 < r ∧
    (∀ u ∈ S.K, ∀ v, dW u v < r → v ∈ S.U u) ∧
    (∀ u ∈ S.K, ∀ z, dV (S.Φ u) z < r → z ∈ S.D u)

/-- The intrinsic convergence provided by Section 2.1. This is a pointwise
condition on members of the two entire leaves, without uniformity in them. -/
structure ContractsAt (dW : M → M → ℝ≥0∞) (dV : N → N → ℝ≥0∞) (u : M) : Prop where
  base : ∀ v ∈ S.W u,
    Tendsto (fun n : ℕ => dW (S.f.symm^[n] u) (S.f.symm^[n] v)) atTop (𝓝 0)
  lifted : ∀ z ∈ S.V (S.Φ u),
    Tendsto (fun n : ℕ => dV (S.F.symm^[n] (S.Φ u)) (S.F.symm^[n] z)) atTop (𝓝 0)

/-- Derive eventual entry, simultaneously for both systems, from intrinsic
convergence and the measurable block's lower bound on disk sizes. -/
theorem plaquesAt_of_contraction {dW : M → M → ℝ≥0∞} {dV : N → N → ℝ≥0∞}
    (hb : S.UniformDisks dW dV) (hc : S.ContractsAt dW dV x) : S.PlaquesAt x := by
  obtain ⟨r, hr, hW, hV⟩ := hb
  constructor
  · intro y hy
    obtain ⟨k, hk⟩ := eventually_atTop.mp ((hc.base y hy).eventually_lt_const hr)
    exact ⟨k, fun n hn hu => hW _ hu _ (hk n hn)⟩
  · intro z hz
    obtain ⟨k, hk⟩ := eventually_atTop.mp ((hc.lifted z hz).eventually_lt_const hr)
    refine ⟨k, fun n hn hu => hV _ hu _ ?_⟩
    rw [S.backward_lift]
    exact hk n hn

end Contraction

section Recurrence

open MeasureTheory

variable [MeasurableSpace M] {μ : Measure M} [IsFiniteMeasure μ]

/-- For a measurable invertible ergodic system, almost every center has arbitrarily
late backward returns to the positive-measure block. First prove that the set of
points that visit the block at least once is conull, then apply this to every shift. -/
theorem ae_returns (hf : Ergodic S.f μ) (hinv : Measurable S.f.symm)
    (hK : MeasurableSet S.K) (hpos : 0 < μ S.K) : ∀ᵐ x ∂μ, S.Returns x := by
  let e : M ≃ᵐ M := ⟨S.f, hf.measurable, hinv⟩
  have hg : Ergodic S.f.symm μ := Ergodic.symm (e := e) hf
  let A : Set M := ⋃ n : ℕ, S.f.symm^[n] ⁻¹' S.K
  have hA : MeasurableSet A := MeasurableSet.iUnion fun n => hK.preimage (hinv.iterate n)
  have hsub : S.K ⊆ A := fun _ h => Set.mem_iUnion.mpr ⟨0, h⟩
  have hback : S.f.symm ⁻¹' A ⊆ A := by
    intro y hy
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (show S.f.symm y ∈ A from hy)
    exact Set.mem_iUnion.mpr ⟨n + 1, hn⟩
  have hvisit : ∀ᵐ y ∂μ, y ∈ A := by
    rcases hg.ae_empty_or_univ_of_preimage_ae_le hA.nullMeasurableSet (ae_of_all _ fun _ hy => hback hy) with
      hzero | hfull
    · exact (hpos.ne' (measure_mono_null hsub (ae_eq_empty.mp hzero))).elim
    · exact ae_eq_univ.mp hfull
  unfold Returns
  refine ae_all_iff.mpr fun k => ?_
  have hshift := (hg.toMeasurePreserving.iterate k).quasiMeasurePreserving.ae hvisit
  refine hshift.mono fun y hy => ?_
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
  refine ⟨n + k, Nat.le_add_left k n, ?_⟩
  rw [Function.iterate_add_apply]
  exact hn

/-- The almost-everywhere conclusion (1.3) using only ergodicity, the local inverse
on the block, and almost-sure entry into the plaques on late returns. -/
theorem ae_entire_leaf_eq (hf : Ergodic S.f μ) (hinv : Measurable S.f.symm)
    (hK : MeasurableSet S.K) (hpos : 0 < μ S.K)
    (hlocal : S.LocalInverse) (hp : ∀ᵐ x ∂μ, S.PlaquesAt x) :
    ∀ᵐ x ∂μ, S.Φ '' S.W x = S.V (S.Φ x) :=
  ((S.ae_returns hf hinv hK hpos).and hp).mono fun _ h => S.entire_leaf_eq hlocal h.1 h.2

open scoped ENNReal

/-- Replace the good block while retaining the dynamics and plaque families. -/
def withBlock (B : Set M) : LeafSystem M N := { S with K := B }

/-- One can start with a countable family of measurable size tests covering a
positive-measure set. A single successful block suffices for almost every center. -/
theorem ae_entire_leaf_eq_of_blocks (hf : Ergodic S.f μ) (hinv : Measurable S.f.symm)
    {dW : M → M → ℝ≥0∞} {dV : N → N → ℝ≥0∞}
    (B : ℕ → Set M) (hm : ∀ i, MeasurableSet (B i)) (hcover : μ (⋃ i, B i) ≠ 0)
    (hlocal : ∀ i, (S.withBlock (B i)).LocalInverse)
    (hd : ∀ i, (S.withBlock (B i)).UniformDisks dW dV)
    (hc : ∀ᵐ x ∂μ, S.ContractsAt dW dV x) :
    ∀ᵐ x ∂μ, S.Φ '' S.W x = S.V (S.Φ x) := by
  obtain ⟨i, hi⟩ := exists_measure_pos_of_not_measure_iUnion_null hcover
  refine (S.withBlock (B i)).ae_entire_leaf_eq hf hinv (hm i) hi (hlocal i) ?_
  refine hc.mono fun x h => (S.withBlock (B i)).plaquesAt_of_contraction (hd i) ?_
  exact ⟨h.base, h.lifted⟩

end Recurrence

end LeafSystem

end InvariantGraphs
