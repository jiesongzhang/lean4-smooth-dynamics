/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Choose

/-!
# Countability of compact smooth covers

Over a compact metrizable base, compact local diffeomorphisms have at
most countably many smooth isomorphism classes over the base. We prove
this directly, without using the classification of covering spaces.

Choose finitely many inverse branches on basic opens whose images cover
the source, extending smoothly over their closures. On each closed
overlap the coincidence set is compact and relatively open. It can
therefore be encoded by a finite union of basic opens, even when the
overlap has infinitely many components. Equal codes give a smooth
isomorphism by matching the inverse branches.
-/

@[expose] public section

open Function Filter Manifold Set TopologicalSpace
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {X Y Z E F H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Z] [ChartedSpace H Z]
    [MetricSpace Y] [SecondCountableTopology Y] [ChartedSpace G Y]
    {p : X → Y} {q : Z → Y}

/-- Basic open labels for the inverse branches and finite descriptions
of their coincidences on each overlap. -/
abbrev CoverCode (Y : Type*) [MetricSpace Y] [SecondCountableTopology Y] :=
  Σ n : ℕ, (Fin n → countableBasis Y) × (Fin n → Fin n → Finset (countableBasis Y))

/-- Smooth inverse branches realizing a given code. -/
structure BranchAtlas (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (p : X → Y) (c : CoverCode Y) where
  branch : Fin c.1 → Y → X
  smooth : ∀ i y, y ∈ closure (c.2.1 i).val → ContMDiffAt J I ∞ (branch i) y
  right : ∀ i y, y ∈ closure (c.2.1 i).val → p (branch i y) = y
  cover : ∀ x, ∃ i, p x ∈ (c.2.1 i).val ∧ (branch i ∘ p) =ᶠ[𝓝 x] id
  overlap : ∀ i j y, y ∈ (c.2.1 i).val → y ∈ (c.2.1 j).val →
    (branch i y = branch j y ↔ ∃ b ∈ c.2.2 i j, y ∈ b.val)

private theorem choose_branch (hp : IsLocalDiffeomorph I J ∞ p) (x : X) :
    ∃ (b : countableBasis Y) (s : Y → X),
      (∀ y ∈ closure b.val, ContMDiffAt J I ∞ s y) ∧
      (∀ y ∈ closure b.val, p (s y) = y) ∧
      {z | p z ∈ b.val ∧ s (p z) = z} ∈ 𝓝 x := by
  have h := hp x
  obtain ⟨A, ha, hca, hs⟩ := exists_mem_nhds_isClosed_subset
    (h.localInverse_open_source.mem_nhds h.localInverse_mem_source)
  obtain ⟨U, hu, hx, hsub⟩ := (isBasis_countableBasis Y).mem_nhds_iff.mp ha
  have hcl := (closure_minimal hsub hca).trans hs
  refine ⟨⟨U, hu⟩, h.localInverse, fun y hy => ?_, fun y hy => ?_, ?_⟩
  · exact h.contMDiffOn_localInverse.contMDiffAt (h.localInverse_open_source.mem_nhds (hcl hy))
  · exact h.localInverse_right_inv (hcl hy)
  · exact inter_mem (hp.contMDiff.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_of_mem_countableBasis hu).mem_nhds hx)) h.localInverse_eventuallyEq_left

private theorem encode_overlap [T2Space X] (hp : IsLocallyInjective p) {K : Set Y}
    (hk : IsCompact K) {s t : Y → X}
    (hs : ∀ y ∈ K, ContinuousAt s y) (ht : ∀ y ∈ K, ContinuousAt t y)
    (hr : ∀ y ∈ K, p (s y) = p (t y)) :
    ∃ B : Finset (countableBasis Y), ∀ y ∈ K, (s y = t y ↔ ∃ b ∈ B, y ∈ b.val) := by
  let A := {y ∈ K | s y = t y}
  have hA : IsCompact A := by
    have hc := hk.isClosed.isClosed_eq (fun y hy => (hs y hy).continuousWithinAt)
      (fun y hy => (ht y hy).continuousWithinAt)
    exact hk.of_isClosed_subset hc (fun _ h => h.1)
  have hex (y : A) : ∃ b : countableBasis Y, y.val ∈ b.val ∧
      ∀ z ∈ b.val, z ∈ K → s z = t z := by
    obtain ⟨U, ho, hy, hi⟩ := hp (s y.val)
    have hy' : t y.val ∈ U := y.property.2 ▸ hy
    have hv := inter_mem ((hs y.val y.property.1).preimage_mem_nhds (ho.mem_nhds hy))
      ((ht y.val y.property.1).preimage_mem_nhds (ho.mem_nhds hy'))
    obtain ⟨B, hb, hB, hsub⟩ := (isBasis_countableBasis Y).mem_nhds_iff.mp hv
    exact ⟨⟨B, hb⟩, hB, fun z hz hk' => hi (hsub hz).1 (hsub hz).2 (hr z hk')⟩
  choose b hb he using hex
  obtain ⟨L, hL⟩ := hA.elim_finite_subcover (fun y => (b y).val)
    (fun y => isOpen_of_mem_countableBasis (b y).property)
    (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hb _⟩)
  classical
  refine ⟨L.image b, fun y hy => ⟨fun heq => ?_, ?_⟩⟩
  · obtain ⟨z, hz, hz'⟩ := mem_iUnion₂.mp (hL ⟨hy, heq⟩)
    exact ⟨b z, Finset.mem_image_of_mem b hz, hz'⟩
  · rintro ⟨B, hB, h⟩
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hB
    exact he z y h hy

private theorem exists_atlas [CompactSpace X] [T2Space X] [CompactSpace Y]
    (hp : IsLocalDiffeomorph I J ∞ p) :
    ∃ c : CoverCode Y, Nonempty (BranchAtlas I J p c) := by
  classical
  choose b s hsm hr hc using choose_branch hp
  let W (x : X) := {z | p z ∈ (b x).val ∧ s x (p z) = z}
  obtain ⟨L, hL⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (W x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hc x)⟩)
  let e := (Fintype.equivFin L).symm
  let f (i : Fin (Fintype.card L)) := (e i).val
  have hex (i j : Fin (Fintype.card L)) :
      ∃ B : Finset (countableBasis Y), ∀ y ∈ closure (b (f i)).val ∩ closure (b (f j)).val,
        (s (f i) y = s (f j) y ↔ ∃ u ∈ B, y ∈ u.val) := by
    exact encode_overlap hp.isLocalHomeomorph.isLocallyInjective
      (isClosed_closure.inter isClosed_closure).isCompact
      (fun y hy => (hsm _ y hy.1).continuousAt)
      (fun y hy => (hsm _ y hy.2).continuousAt)
      (fun y hy => (hr _ y hy.1).trans (hr _ y hy.2).symm)
  choose D hD using hex
  refine ⟨⟨_, b ∘ f, D⟩, ⟨⟨s ∘ f, fun i => hsm _, fun i => hr _, ?_, ?_⟩⟩⟩
  · intro x
    obtain ⟨z, hz, hx⟩ := mem_iUnion₂.mp (hL (mem_univ x))
    obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
    have hfi : f i = z := congrArg Subtype.val hi
    have hw : W (f i) ∈ 𝓝 x := by rw [hfi]; exact mem_interior_iff_mem_nhds.mp hx
    exact ⟨i, (mem_of_mem_nhds hw).1, Eventually.mono hw fun _ h => h.2⟩
  · exact fun i j y hi hj => hD i j y ⟨subset_closure hi, subset_closure hj⟩

variable {c : CoverCode Y} (A : BranchAtlas I J p c) (B : BranchAtlas I J q c)

private noncomputable def BranchAtlas.change (x : X) : Z :=
  B.branch (A.cover x).choose (p x)

private theorem BranchAtlas.change_apply {i : Fin c.1} {x : X} (h : p x ∈ (c.2.1 i).val)
    (he : A.branch i (p x) = x) : A.change B x = B.branch i (p x) := by
  obtain ⟨ha, ha'⟩ := (A.cover x).choose_spec
  apply (B.overlap _ _ _ ha h).mpr
  apply (A.overlap _ _ _ ha h).mp
  exact ha'.eq_of_nhds.trans he.symm

private theorem BranchAtlas.project (x : X) : q (A.change B x) = p x :=
  B.right _ _ (subset_closure (A.cover x).choose_spec.1)

private theorem BranchAtlas.inverse : LeftInverse (B.change A) (A.change B) := by
  intro x
  let i := (A.cover x).choose
  obtain ⟨ha, ha'⟩ := (A.cover x).choose_spec
  have h := A.project B x
  rw [B.change_apply A (i := i) (by rw [h]; exact ha) (by rw [h]; rfl), h]
  exact ha'.eq_of_nhds

private theorem BranchAtlas.smooth_change (hp : IsLocalDiffeomorph I J ∞ p) :
    ContMDiff I I ∞ (A.change B) := by
  intro x
  obtain ⟨i, hi, h⟩ := A.cover x
  apply ((B.smooth i _ (subset_closure hi)).comp x (hp.contMDiff x)).congr_of_eventuallyEq
  have hU := hp.contMDiff.continuous.continuousAt.preimage_mem_nhds
    ((isOpen_of_mem_countableBasis (c.2.1 i).property).mem_nhds hi)
  filter_upwards [hU, h] with y hy he
  exact A.change_apply B hy he

private noncomputable def BranchAtlas.diffeo (hp : IsLocalDiffeomorph I J ∞ p)
    (hq : IsLocalDiffeomorph I J ∞ q) : X ≃ₘ⟮I, I⟯ Z :=
  ⟨⟨A.change B, B.change A, A.inverse B, B.inverse A⟩, A.smooth_change B hp,
    B.smooth_change A hq⟩

/-- Every family of compact smooth local diffeomorphisms over one
compact second-countable metric space has countably many representatives
up to smooth isomorphism over the base. -/
theorem countable_cover_family [CompactSpace Y] {κ : Type*} {M : κ → Type*}
    [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, T2Space (M k)]
    {π : ∀ k, M k → Y} (hp : ∀ k, IsLocalDiffeomorph I J ∞ (π k)) :
    ∃ S : Set κ, S.Countable ∧ ∀ i, ∃ j ∈ S, ∃ P : M i ≃ₘ⟮I, I⟯ M j,
      ∀ x, π j (P x) = π i x := by
  choose c hc using fun i => exists_atlas (hp i)
  have hex (d : Set.range c) : ∃ i, c i = d.val := d.property
  choose rep hr using hex
  refine ⟨Set.range rep, Set.countable_range rep, fun i => ?_⟩
  let d : Set.range c := ⟨c i, i, rfl⟩
  let A := (hc i).some
  have hj : Nonempty (BranchAtlas I J (π (rep d)) (c i)) := by
    have he : c (rep d) = c i := hr d
    exact he ▸ hc (rep d)
  let B := hj.some
  exact ⟨rep d, Set.mem_range_self _, A.diffeo B (hp i) (hp (rep d)), A.project B⟩

end SmoothDynamics.RankOne
