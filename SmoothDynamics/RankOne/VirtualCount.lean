/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.ExpansiveFactors
public import SmoothDynamics.RankOne.FiniteCoverCount
import Mathlib.Data.Set.Pairwise.Lattice
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Tactic.Choose

/-!
# Forgetting markings on finite covers

For a fixed parameter there are at most countably many targets obtainable
from positive powers of its lifts by smooth factor maps. We allow any
countable collection of connected compact source covers. The target
manifold is fixed and the target covers need never be enumerated, by
`SmoothFactor.of_conjugacy`.

A maximal pairwise separation argument then gives as many inequivalent
parameters as there were parameters, without assuming that the comparison
relation is transitive. A smooth conjugacy of lifts supplies comparisons
in both directions, possibly with different source covers.
-/

@[expose] public section

open Function Manifold Set TopologicalSpace
open scoped ContDiff Cardinal

namespace SmoothDynamics.RankOne

variable {ι : Type*}

/-- Separate an uncountable family with countably many outgoing
comparisons at each parameter. Only mutual comparisons are excluded. -/
theorem select_no_mutual [Uncountable ι] (B : ι → Set ι) (hc : ∀ i, (B i).Countable) :
    ∃ u : ι → ι, Injective u ∧ ∀ i j, u j ∈ B (u i) → u i ∈ B (u j) → i = j := by
  let R (i j : ι) : Prop := j ∉ B i ∨ i ∉ B j
  have hex : ∃ S : Set ι, Maximal (fun S : Set ι => S.Pairwise R) S := by
    apply zorn_subset {S : Set ι | S.Pairwise R}
    intro c hsub hchain
    exact ⟨⋃₀ c, (pairwise_sUnion hchain.directedOn).mpr (fun _ h => hsub h),
      fun _ h => subset_sUnion_of_mem h⟩
  obtain ⟨S, hS, hmax⟩ := hex
  have hcover (t : ι) : ∃ i : S, t ∈ insert i.val (B i) := by
    by_contra! hn
    have h : (insert t S).Pairwise R := hS.insert fun b hb _ => by
      have hnb : t ∉ B b := fun ht => hn ⟨b, hb⟩ (mem_insert_of_mem _ ht)
      exact ⟨Or.inr hnb, Or.inl hnb⟩
    have ht := hmax h (subset_insert _ _) (mem_insert t S)
    exact hn ⟨t, ht⟩ (mem_insert _ _)
  choose f hf using hcover
  have hcard : #ι ≤ #S := by
    by_contra! hlt
    obtain ⟨i, hi⟩ := Cardinal.exists_uncountable_fiber f hlt
    have hsub : f ⁻¹' {i} ⊆ insert i.val (B i) := by
      intro t ht
      have he : f t = i := ht
      exact he ▸ hf t
    exact (uncountable_iff_not_countable _).mp hi (((hc i).insert i.val).mono hsub).to_subtype
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hcard
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i j hij hji => ?_⟩
  by_contra hn
  exact (hS (e i).property (e j).property
    (fun h => hn (e.injective (Subtype.ext h)))).elim (fun h => h hij) (fun h => h hji)

variable {X Y : Type*} {E F H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
    [TopologicalSpace X] [ChartedSpace H X] [MetricSpace Y] [ChartedSpace G Y]

/-- A power of the target is a smooth factor of a lift of the
corresponding power of the source. -/
def LiftedFactor (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (π : X → Y) (g b : Equiv.Perm Y) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ f : Equiv.Perm X, Continuous f ∧ Semiconj π f (g ^ n : Equiv.Perm Y) ∧
    SmoothFactor I J f (b ^ n)

variable {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [CompactSpace Y] [SecondCountableTopology Y] {g : Equiv.Perm Y} {ε : ℝ}

/-- Count all parameters obtainable via powers on one source cover,
including all continuous lifts of each power. -/
theorem ExpansiveAt.countable_liftedFactors
    [CompactSpace X] [ConnectedSpace X] [T2Space X] [SecondCountableTopology X]
    (he : ExpansiveAt g ε) (hg : Continuous g) (I : ModelWithCorners ℝ E H)
    {π : X → Y} (hp : IsLocallyInjective π) (hf : ∀ y, (π ⁻¹' {y}).Finite)
    (b : Equiv.Perm Y) (β : ι → Equiv.Perm Y) (h : ι → Y ≃ₜ Y)
    (hc : ∀ t, Semiconj (h t) g (β t))
    (hs : ∀ t s, ContMDiff J J ∞ (h t ∘ (h s).symm) → t = s) :
    Set.Countable {t | LiftedFactor I J π b (β t)} := by
  have hi : Continuous g.symm :=
    (g.toHomeomorphOfContinuousClosed hg hg.isClosedMap).symm.continuous
  let U (n : ℕ) := {f : Equiv.Perm X | Continuous f ∧ Semiconj π f (b ^ n : Equiv.Perm Y)}
  let B (n : ℕ) := ⋃ f ∈ U n, {t | SmoothFactor I J f (β t ^ n)}
  have hB (n : ℕ) (hn : 0 < n) : (B n).Countable := by
    obtain ⟨d, hd⟩ := he.power (CompactSpace.uniformContinuous_of_continuous hg)
      (CompactSpace.uniformContinuous_of_continuous hi) hn
    refine (finite_lifts hp hf (b ^ n : Equiv.Perm Y)).countable.biUnion fun f _ =>
      hd.countable_factors I f (fun t => β t ^ n) h (fun t => ?_) hs
    rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow]
    exact (hc t).iterate_right n
  refine (Set.countable_iUnion (fun n : ℕ => Set.countable_iUnion (hB n))).mono ?_
  rintro t ⟨n, hn, f, hcf, hπ, hsf⟩
  exact mem_iUnion₂.mpr ⟨n, hn, mem_iUnion₂.mpr ⟨f, ⟨hcf, hπ⟩, hsf⟩⟩

variable {κ : Type*} [Countable κ] {M : κ → Type*} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace H (M k)] [∀ k, CompactSpace (M k)] [∀ k, T2Space (M k)]
    [∀ k, ConnectedSpace (M k)] [∀ k, SecondCountableTopology (M k)]

/-- Simultaneous separation over a countable family of source covers.
One can index the covers by the finite-index subgroups of a finitely
generated group, using `countable_finiteIndex`. -/
theorem ExpansiveAt.inequivalent_lifts [Uncountable ι]
    (he : ExpansiveAt g ε) (hg : Continuous g) (I : ModelWithCorners ℝ E H)
    (π : ∀ k, M k → Y) (hp : ∀ k, IsLocallyInjective (π k))
    (hf : ∀ k y, (π k ⁻¹' {y}).Finite)
    (β : ι → Equiv.Perm Y) (h : ι → Y ≃ₜ Y)
    (hc : ∀ t, Semiconj (h t) g (β t))
    (hs : ∀ t s, ContMDiff J J ∞ (h t ∘ (h s).symm) → t = s) :
    ∃ u : ι → ι, Injective u ∧ ∀ i j k l,
      LiftedFactor I J (π k) (β (u i)) (β (u j)) →
      LiftedFactor I J (π l) (β (u j)) (β (u i)) → i = j := by
  let B (s : ι) := ⋃ k, {t | LiftedFactor I J (π k) (β s) (β t)}
  have hB (s : ι) : (B s).Countable := Set.countable_iUnion fun k =>
    he.countable_liftedFactors hg I (hp k) (hf k) (β s) β h hc hs
  obtain ⟨u, hi, hu⟩ := select_no_mutual B hB
  exact ⟨u, hi, fun i j k l hij hji =>
    hu i j (mem_iUnion.mpr ⟨k, hij⟩) (mem_iUnion.mpr ⟨l, hji⟩)⟩

end SmoothDynamics.RankOne
