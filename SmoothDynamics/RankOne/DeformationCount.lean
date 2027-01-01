/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Deformation
public import SmoothDynamics.RankOne.Expansivity
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Tactic.Choose

/-!
# Forgetting the marking in Theorem B

An expansive target has at most countably many continuous semiconjugacies
from a compact metrizable source. For a marked family this bounds the
number of parameters in any one smooth conjugacy class. The two spaces
need not agree, so the argument also applies to each fixed pair of
pointed covers. The selection lemma permits a countable list of such
comparisons per parameter.
-/

@[expose] public section

open Function Manifold TopologicalSpace
open scoped ContDiff Cardinal

namespace SmoothDynamics.RankOne

variable {X Y ι : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MetricSpace Y] [SecondCountableTopology Y]

/-- Any injectively indexed family of continuous semiconjugacies to an
expansive map is countable. No regularity is required of the source map. -/
theorem ExpansiveAt.countable_family {f : Equiv.Perm X} {g : Equiv.Perm Y} {ε : ℝ}
    (he : ExpansiveAt g ε) {p : ι → C(X, Y)}
    (hp : ∀ i, Semiconj (p i) f g) (hi : Injective p) : Countable ι := by
  obtain ⟨s, hs, hd⟩ := exists_countable_dense C(X, Y)
  have hex (i : ι) : ∃ z : s, dist (p i) z.val < ε / 2 := by
    obtain ⟨z, hz, hzs⟩ := Metric.dense_iff.mp hd (p i) _ (half_pos he.1)
    exact ⟨⟨z, hzs⟩, by rwa [dist_comm]⟩
  choose z hz using hex
  have hzi : Injective z := by
    intro i j hij
    apply hi
    apply ContinuousMap.ext
    apply congrFun
    apply he.unique (hp i) (hp j)
    intro x
    refine (ContinuousMap.dist_apply_le_dist x).trans_lt ?_
    have hj := hz j
    rw [← hij, dist_comm] at hj
    exact (dist_triangle _ (z i).val _).trans_lt
      ((add_lt_add (hz i) hj).trans_eq (add_halves ε))
  let _ := hs.to_subtype
  exact hzi.countable

variable {E F H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [ChartedSpace H X] [ChartedSpace G Y]

/-- A smooth conjugacy need not preserve the marking. Nevertheless the
target marking determines the parameter up to at most countably many
choices if no two markings differ by a smooth map. -/
theorem ExpansiveAt.countable_conjugate_parameters {g : Equiv.Perm Y} {ε : ℝ}
    (he : ExpansiveAt g ε) (f : Equiv.Perm X) (β : ι → Equiv.Perm Y) (h : ι → Y ≃ₜ Y)
    (hc : ∀ t, Semiconj (h t) g (β t))
    (hs : ∀ t s, ContMDiff J J ∞ (h t ∘ (h s).symm) → t = s) :
    Set.Countable {t | ∃ P : X ≃ₘ⟮I, J⟯ Y, Semiconj P f (β t)} := by
  let T := {t | ∃ P : X ≃ₘ⟮I, J⟯ Y, Semiconj P f (β t)}
  choose P hP using fun t : T => t.property
  let p : T → C(X, Y) := fun t =>
    ⟨(h t).symm ∘ P t, (h t).symm.continuous.comp (P t).contMDiff.continuous⟩
  have hp (t : T) : Semiconj (p t) f g :=
    ((hc t).inverse_left (h t).symm_apply_apply (h t).apply_symm_apply).comp_left (hP t)
  refine Set.countable_coe_iff.mp (he.countable_family hp ?_)
  intro t s heq
  apply Subtype.ext
  apply hs
  have he : h t ∘ (h s).symm = P t ∘ (P s).symm := by
    funext y
    have e := DFunLike.congr_fun heq ((P s).symm y)
    change (h t).symm (P t ((P s).symm y)) = (h s).symm (P s ((P s).symm y)) at e
    rw [Diffeomorph.apply_symm_apply] at e
    rw [comp_apply, comp_apply, ← e, Homeomorph.apply_symm_apply]
  rw [he]
  exact (P t).contMDiff.comp (P s).symm.contMDiff

/-- From a countable collection of comparisons, each accounting for
countably many targets, choose as many inequivalent parameters as there
were parameters to start with. This works for any uncountable index set,
without regularity assumptions on its cardinality. -/
theorem select_inequivalent {κ : Type*} [Uncountable ι] [Countable κ] (r : Setoid ι)
    (B : ι → κ → Set ι) (hc : ∀ s k, (B s k).Countable)
    (hB : ∀ s t, r.r s t → ∃ k, t ∈ B s k) :
    ∃ u : ι → ι, ∀ i j, r.r (u i) (u j) → i = j := by
  let _ := r
  have hcard : #ι ≤ #(Quotient r) := by
    by_contra! hlt
    obtain ⟨q, hq⟩ := Cardinal.exists_uncountable_fiber (Quotient.mk r) hlt
    have hsub : Quotient.mk r ⁻¹' {q} ⊆ ⋃ k, B q.out k := by
      intro t ht
      exact Set.mem_iUnion.mpr (hB _ _ (Quotient.exact (q.out_eq.trans
        (show Quotient.mk r t = q from ht).symm)))
    exact (uncountable_iff_not_countable _).mp hq
      ((Set.countable_iUnion (hc q.out)).mono hsub).to_subtype
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hcard
  refine ⟨fun i => (e i).out, fun i j hij => e.injective ?_⟩
  exact (e i).out_eq.symm.trans ((Quotient.sound hij).trans (e j).out_eq)

/-- From an uncountable family of mutually nonsmooth changes of marking
one can extract a family of the same cardinality whose actions are
pairwise smoothly inequivalent, even after forgetting the markings. -/
theorem ExpansiveAt.inequivalent_parameters [CompactSpace Y] [Uncountable ι]
    {g : Equiv.Perm Y} {ε : ℝ} (he : ExpansiveAt g ε)
    (β : ι → Equiv.Perm Y) (h : ι → Y ≃ₜ Y)
    (hc : ∀ t, Semiconj (h t) g (β t))
    (hs : ∀ t s, ContMDiff J J ∞ (h t ∘ (h s).symm) → t = s) :
    ∃ u : ι → ι, ∀ i j, (∃ P : Y ≃ₘ⟮J, J⟯ Y, Semiconj P (β (u i)) (β (u j))) → i = j := by
  let r : Setoid ι := {
    r := fun i j => ∃ P : Y ≃ₘ⟮J, J⟯ Y, Semiconj P (β i) (β j)
    iseqv := {
      refl := fun i => ⟨Diffeomorph.refl J Y ∞, fun _ => rfl⟩
      symm := by
        rintro i j ⟨P, hP⟩
        exact ⟨P.symm, hP.inverse_left P.symm_apply_apply P.apply_symm_apply⟩
      trans := by
        rintro i j k ⟨P, hP⟩ ⟨Q, hQ⟩
        exact ⟨P.trans Q, hQ.comp_left hP⟩ } }
  exact select_inequivalent r (fun i (_ : Unit) => {j | r.r i j})
    (fun i _ => he.countable_conjugate_parameters (I := J) (β i) β h hc hs)
    (fun _ _ hij => ⟨(), hij⟩)

end SmoothDynamics.RankOne
