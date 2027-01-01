/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.ActionCovers
public import SmoothDynamics.RankOne.CoverAtlas

/-!
# Separation on all connected finite covers

A cover is given by a surjective local diffeomorphism from a compact
connected Hausdorff second-countable manifold. The comparison may use
different covers on the two sides. Every such cover is smoothly
isomorphic over the base to one in a countable list, by the finite
atlas argument. Transporting the restricted actions across these
isomorphisms reduces virtual conjugacy to the counted comparisons.
-/

@[expose] public section

open Function Manifold TopologicalSpace
open scoped ContDiff

namespace SmoothDynamics.RankOne

universe u

variable {Γ Y X X' Z ι : Type*} [Group Γ] {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace X'] [ChartedSpace H X']
    [TopologicalSpace Z] [ChartedSpace H Z]

/-- Changing the source by an isomorphism over the base transports all
the data of a virtual comparison, including the lifted action. -/
theorem ConjugateActionLifts.change_source {p : X → Y} {p' : X' → Y} {q : Z → Y}
    {α β : Γ →* Equiv.Perm Y} (h : ConjugateActionLifts I p q α β)
    (R : X ≃ₘ⟮I, I⟯ X') (hr : ∀ x, p' (R x) = p x) :
    ConjugateActionLifts I p' q α β := by
  obtain ⟨K, hK, f, b, P, hP⟩ := h
  let F := R.toEquiv.permCongrHom.toMonoidHom.comp f
  have he (k : K) (x : X') : F k x = R (f k (R.symm x)) := rfl
  refine ⟨K, hK, F, b, R.symm.trans P, fun k => ?_⟩
  obtain ⟨hf, hb, hp, hq, hc⟩ := hP k
  refine ⟨R.contMDiff.continuous.comp (hf.comp R.symm.contMDiff.continuous), hb, ?_, hq, ?_⟩
  · intro x
    rw [he, hr, hp, ← hr, R.apply_symm_apply]
  · intro x
    change P (R.symm (F k x)) = b k (P (R.symm x))
    rw [he, R.symm_apply_apply, hc]

variable [MetricSpace Y] [ChartedSpace H Y]

/-- A connected finite cover in smooth coordinates. -/
structure SmoothCover (I : ModelWithCorners ℝ E H) (Y : Type*) [MetricSpace Y]
    [ChartedSpace H Y] where
  /-- Total space. -/
  Space : Type u
  [topology : TopologicalSpace Space]
  [charts : ChartedSpace H Space]
  [compact : CompactSpace Space]
  [hausdorff : T2Space Space]
  [connected : ConnectedSpace Space]
  [secondCountable : SecondCountableTopology Space]
  /-- Projection to the fixed manifold. -/
  proj : Space → Y
  /-- The smooth structure is locally pulled back from the base. -/
  localDiffeo : IsLocalDiffeomorph I I ∞ proj
  /-- Every point has a lift. -/
  surj : Surjective proj

attribute [instance] SmoothCover.topology SmoothCover.charts SmoothCover.compact
  SmoothCover.hausdorff SmoothCover.connected SmoothCover.secondCountable

/-- Smooth virtual conjugacy, allowing the choice of both covers, the
finite-index subgroup and the lifts to vary with the parameters. -/
def VirtuallyConjugate (I : ModelWithCorners ℝ E H) (α β : Γ →* Equiv.Perm Y) : Prop :=
  ∃ C D : SmoothCover.{u} I Y, ConjugateActionLifts I C.proj D.proj α β

variable [CompactSpace Y] [SecondCountableTopology Y]

/-- For any fixed source action, only countably many parameters allow a
virtual smooth comparison to that source. -/
theorem ExpansiveAt.countable_virtual_class
    {g : Equiv.Perm Y} {ε : ℝ} (he : ExpansiveAt g ε) (hg : Continuous g)
    (α : Γ →* Equiv.Perm Y) (β : ι → Γ →* Equiv.Perm Y) (a : Γ) (h : ι → Y ≃ₜ Y)
    (hc : ∀ t, Semiconj (h t) g (β t a))
    (hn : ∀ t s, ContMDiff I I ∞ (h t ∘ (h s).symm) → t = s) :
    Set.Countable {t | VirtuallyConjugate.{u} I α (β t)} := by
  obtain ⟨S, hs, hr⟩ := countable_cover_family
    (M := fun C : SmoothCover.{u} I Y => C.Space)
    (π := fun C => C.proj) (fun C => C.localDiffeo)
  let _ := hs.to_subtype
  let T (C : S) := {t | LiftedFactor I I C.val.proj (α a) (β t a)}
  have hT (C : S) : (T C).Countable :=
    he.countable_liftedFactors hg I C.val.localDiffeo.isLocalHomeomorph.isLocallyInjective
      (finite_fibers C.val.localDiffeo) (α a) (fun t => β t a) h hc hn
  refine (Set.countable_iUnion hT).mono ?_
  rintro t ⟨C, D, hCD⟩
  obtain ⟨A, hA, P, hP⟩ := hr C
  exact Set.mem_iUnion.mpr ⟨⟨A, hA⟩, (hCD.change_source P hP).factor D.localDiffeo D.surj a⟩

/-- Extract a family indexed by the original uncountable parameter set
which remains smoothly inequivalent on all connected finite covers. -/
theorem ExpansiveAt.virtually_inequivalent [Uncountable ι]
    {g : Equiv.Perm Y} {ε : ℝ} (he : ExpansiveAt g ε) (hg : Continuous g)
    (β : ι → Γ →* Equiv.Perm Y) (a : Γ) (h : ι → Y ≃ₜ Y)
    (hc : ∀ t, Semiconj (h t) g (β t a))
    (hn : ∀ t s, ContMDiff I I ∞ (h t ∘ (h s).symm) → t = s) :
    ∃ w : ι → ι, Injective w ∧ ∀ i j,
      VirtuallyConjugate.{u} I (β (w i)) (β (w j)) → i = j := by
  obtain ⟨S, hs, hr⟩ := countable_cover_family
    (M := fun C : SmoothCover.{u} I Y => C.Space)
    (π := fun C => C.proj) (fun C => C.localDiffeo)
  let _ := hs.to_subtype
  obtain ⟨w, hi, hw⟩ := he.inequivalent_action_lifts hg
    (M := fun C : S => C.val.Space) (π := fun C => C.val.proj)
    (fun C => C.val.localDiffeo) (fun C => C.val.surj) β a h hc hn
  refine ⟨w, hi, ?_⟩
  rintro i j ⟨C, D, hCD⟩
  obtain ⟨A, hA, P, hP⟩ := hr C
  obtain ⟨B, hB, Q, hQ⟩ := hr D
  exact hw i j ⟨A, hA⟩ ⟨B, hB⟩
    (((hCD.change_source P hP).symm.change_source Q hQ).symm)

end SmoothDynamics.RankOne
