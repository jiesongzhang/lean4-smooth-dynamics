/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Logic.Function.Conjugate
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Closure

/-!
# Maximal invariant quotients

The common input to continuous and smooth descent is fiberwise constancy.
For the topological argument we use the smallest closed equivalence
relation containing the pairs of points on the same orbit.
-/

@[expose] public section

open Function Topology Filter

namespace SmoothDynamics.RankOne

variable {X Y Z : Type*} {q : X → Y} {f : X → Z}

/-- No choice of continuous section is needed for this algebraic step. -/
theorem existsUnique_descend (hq : Surjective q)
    (h : ∀ x y, q x = q y → f x = f y) : ∃! g : Y → Z, g ∘ q = f := by
  obtain ⟨s, hs⟩ := hq.hasRightInverse
  have hh : (f ∘ s) ∘ q = f := funext fun x ↦ h (s (q x)) x (hs (q x))
  have hinj : Injective (fun g : Y → Z ↦ g ∘ q) := hq.injective_comp_right
  exact ⟨f ∘ s, hh, fun _ hg ↦ hinj (hg.trans hh.symm)⟩

theorem existsUnique_continuous_descend [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (hq : IsQuotientMap q) (hf : Continuous f)
    (h : ∀ x y, q x = q y → f x = f y) :
    ∃! g : Y → Z, Continuous g ∧ g ∘ q = f := by
  obtain ⟨g, hg, hu⟩ := existsUnique_descend hq.surjective h
  refine ⟨g, ⟨hq.continuous_iff.mpr ?_, hg⟩, fun i hi ↦ hu i hi.2⟩
  rw [hg]
  exact hf

variable {Γ : Type*} [TopologicalSpace X]

/-- The intersection of all closed equivalence relations containing orbit
pairs. The indexing type may be the subgroup itself. -/
def OrbitRelated (a : Γ → X → X) (x y : X) : Prop :=
  ∀ r : X → X → Prop, Equivalence r → IsClosed {p : X × X | r p.1 p.2} →
    (∀ t z, r z (a t z)) → r x y

variable {a : Γ → X → X} {x y z : X}

theorem OrbitRelated.refl (a : Γ → X → X) (x : X) : OrbitRelated a x x :=
  fun _ e _ _ ↦ e.refl x

theorem OrbitRelated.of_action (a : Γ → X → X) (t : Γ) (x : X) :
    OrbitRelated a x (a t x) :=
  fun _ _ _ ho ↦ ho t x

theorem OrbitRelated.symm (h : OrbitRelated a x y) : OrbitRelated a y x :=
  fun r e hc ho ↦ e.symm (h r e hc ho)

theorem OrbitRelated.trans (h : OrbitRelated a x y) (h' : OrbitRelated a y z) :
    OrbitRelated a x z :=
  fun r e hc ho ↦ e.trans (h r e hc ho) (h' r e hc ho)

theorem orbitRelated_equivalence (a : Γ → X → X) : Equivalence (OrbitRelated a) := by
  refine ⟨OrbitRelated.refl a, ?_, ?_⟩
  · intro x y h
    exact h.symm
  · intro x y z h k
    exact h.trans k

/-- The defining intersection is closed, even when the orbit relation
itself is not. -/
theorem isClosed_orbitRelated (a : Γ → X → X) :
    IsClosed {p : X × X | OrbitRelated a p.1 p.2} := by
  apply isClosed_of_closure_subset
  intro p hp r e hc ho
  have hsub : {z : X × X | OrbitRelated a z.1 z.2} ⊆ {z : X × X | r z.1 z.2} := by
    intro z hz
    change OrbitRelated a z.1 z.2 at hz
    exact hz r e hc ho
  exact closure_minimal hsub hc hp

theorem OrbitRelated.eq_of_invariant [TopologicalSpace Z] [T2Space Z]
    (h : OrbitRelated a x y) (hf : Continuous f) (hi : ∀ t u, f (a t u) = f u) :
    f x = f y :=
  h (fun u v ↦ f u = f v) ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h k ↦ h.trans k⟩
    (isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd)) (fun t u ↦ (hi t u).symm)

/-- For a continuous invariant map into a Hausdorff space, identifying the
fibers reduces to checking one inclusion. -/
theorem orbitRelated_iff_same_fiber [TopologicalSpace Y] [T2Space Y]
    (hq : Continuous q) (hi : ∀ t u, q (a t u) = q u)
    (h : ∀ u v, q u = q v → OrbitRelated a u v) :
    OrbitRelated a x y ↔ q x = q y :=
  ⟨fun hxy ↦ hxy.eq_of_invariant hq hi, h x y⟩

/-- Limits of orbit pairs remain related, allowing the starting points to
vary. Taking the limit in each coordinate avoids any choice of a metric. -/
theorem orbitRelated_of_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → X} {t : ι → Γ}
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto (fun i ↦ a (t i) (u i)) l (𝓝 y)) :
    OrbitRelated a x y := by
  intro r _ hc ho
  exact hc.mem_of_tendsto (hu.prodMk_nhds hv)
    (Eventually.of_forall fun i ↦ ho (t i) (u i))

/-- Regional proximality implies equality of all continuous invariants. -/
theorem orbitRelated_of_common_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {u v : ι → X} {t : ι → Γ} (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y))
    (h₁ : Tendsto (fun i ↦ a (t i) (u i)) l (𝓝 z))
    (h₂ : Tendsto (fun i ↦ a (t i) (v i)) l (𝓝 z)) : OrbitRelated a x y :=
  (orbitRelated_of_limit (a := a) (t := t) hu h₁).trans
    (orbitRelated_of_limit (a := a) (t := t) hv h₂).symm

/-- If each fiber lies in one class of the closed orbit relation, every
continuous invariant map with Hausdorff target descends uniquely. -/
theorem maximal_continuous [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    (hq : IsQuotientMap q) (h : ∀ u v, q u = q v → OrbitRelated a u v)
    (hf : Continuous f) (hi : ∀ t u, f (a t u) = f u) :
    ∃! g : Y → Z, Continuous g ∧ g ∘ q = f :=
  existsUnique_continuous_descend hq hf fun u v hv ↦ (h u v hv).eq_of_invariant hf hi

/-- Transport the intrinsic relation by a continuous semiconjugacy. -/
theorem OrbitRelated.map [TopologicalSpace Y] {b : Γ → Y → Y}
    (h : OrbitRelated a x y) (hc : Continuous q) (he : ∀ t, Semiconj q (a t) (b t)) :
    OrbitRelated b (q x) (q y) := by
  intro r e hcl ho
  refine h (fun u v ↦ r (q u) (q v)) ?_ ?_ ?_
  · exact ⟨fun _ ↦ e.refl _, fun hj ↦ e.symm hj, fun hi hj ↦ e.trans hi hj⟩
  · exact hcl.preimage ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))
  · intro t z
    rw [he t z]
    exact ho t _

end SmoothDynamics.RankOne
