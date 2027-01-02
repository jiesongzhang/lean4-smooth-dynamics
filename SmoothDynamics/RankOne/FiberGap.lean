/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.TranslatedFibers
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas

/-!
# Local cosets of a normal subgroup

For a right action on a left lattice quotient, points over the same
base point are related by the normal subgroup. The stabilizer on the
base can be larger. It is covered by countably many translates of the
closed normal subgroup, one for each stabilizer element upstairs. The
Baire theorem isolates the identity coset near the identity. This gives
the local fiber test on every neutral subgroup without assuming a
separate lattice theorem for the projected stabilizer.
-/

@[expose] public section

open Filter Function Set Topology TopologicalSpace

namespace SmoothDynamics.RankOne.RightTranslations

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RightTranslations G X} {q : X → Y} {x : X} {N : Subgroup G}

/-- Local freeness implies countability of the stabilizer for a
second-countable acting group. -/
theorem countable_stabilizer [SecondCountableTopology G]
    (h : ∀ᶠ g in 𝓝 (1 : G), R.act g x = x → g = 1) :
    {g | R.act g x = x}.Countable := by
  let S := {g | R.act g x = x}
  have : DiscreteTopology S := by
    rw [discreteTopology_subtype_iff']
    intro g hg
    have ht : Tendsto (fun z ↦ z * g⁻¹) (𝓝 g) (𝓝 (1 : G)) := by
      simpa using (show Tendsto id (𝓝 g) (𝓝 g) from tendsto_id).mul_const g⁻¹
    obtain ⟨U, hU, hu, hx⟩ := mem_nhds_iff.mp (ht.eventually h)
    refine ⟨U, hu, Set.ext fun z ↦ ?_⟩
    constructor
    · rintro ⟨hz, hz'⟩
      have ht' : R.act (z * g⁻¹) x = x := by
        have hzg : R.act z x = R.act g x :=
          (show R.act z x = x from hz').trans (show R.act g x = x from hg).symm
        rw [R.mul, hzg, ← R.mul, mul_inv_cancel, R.one]
      exact mul_inv_eq_one.mp (hU hz ht')
    · rintro rfl
      exact ⟨hx, hg⟩
  exact countable_coe_iff.mp (separableSpace_iff_countable.mp inferInstance)

/-- At the identity a short translation fixes the image of `x` precisely
when its group element belongs to the normal subgroup. -/
theorem fiber_gap [LocallyCompactSpace G] [T2Space G] [N.Normal]
    (hN : IsClosed (N : Set G)) (h : ∀ a b, q a = q b ↔ ∃ n ∈ N, R.act n a = b)
    (hx : IsClosed {g | q (R.act g x) = q x})
    (hc : {g | R.act g x = x}.Countable) :
    ∀ᶠ g in 𝓝 (1 : G), q (R.act g x) = q x ↔ g ∈ N := by
  let S := {g | R.act g x = x}
  let F := {g | q (R.act g x) = q x}
  let e : F := ⟨1, by simp only [F, mem_ofPred_eq, R.one]⟩
  let A : S → Set F := fun s ↦ {g | (s : G)⁻¹ * g ∈ N}
  have ha (s : S) : IsClosed (A s) :=
    hN.preimage (continuous_const.mul continuous_subtype_val)
  have hall : ⋃ s, A s = univ := by
    apply eq_univ_of_forall
    intro g
    obtain ⟨n, hn, he⟩ := (h _ _).mp (show q (R.act g x) = q x from g.property)
    let s : S := ⟨(g : G) * n, by
      change R.act ((g : G) * n) x = x
      rw [R.mul]
      exact he⟩
    refine mem_iUnion.mpr ⟨s, ?_⟩
    change ((g : G) * n)⁻¹ * (g : G) ∈ N
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact N.inv_mem hn
  have : Countable S := countable_coe_iff.mpr hc
  have : Nonempty F := ⟨e⟩
  have : LocallyCompactSpace F := hx.locallyCompactSpace
  obtain ⟨s, w, hw⟩ := nonempty_interior_of_iUnion_of_closed ha hall
  have hsw : (s : G)⁻¹ * (w : G) ∈ N := show w ∈ A s from interior_subset hw
  have hR := preservesFibers_of_normal h
  let T : F → F := fun g ↦ ⟨(w : G) * (g : G), by
    change q (R.act ((w : G) * (g : G)) x) = q x
    rw [R.mul]
    exact (hR w.property g).trans g.property⟩
  have hT : Continuous T := (continuous_const.mul continuous_subtype_val).subtype_mk _
  have hz : T e = w := Subtype.ext (mul_one _)
  have he : ∀ᶠ g : F in 𝓝 e, (g : G) ∈ N := by
    have ht : Tendsto T (𝓝 e) (𝓝 w) := hz ▸ hT.tendsto e
    filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hw)] with g hg
    apply (N.mul_mem_cancel_left hsw).mp
    rw [mul_assoc]
    exact hg
  obtain ⟨U, hU, hu⟩ := (mem_nhds_subtype F e _).mp he
  filter_upwards [show U ∈ 𝓝 (1 : G) from hU] with g hg
  exact ⟨fun hq ↦ hu (a := ⟨g, hq⟩) hg, fun hn ↦ ((h _ _).mpr ⟨g, hn, rfl⟩).symm⟩

omit [IsTopologicalGroup G] in
/-- Pull the identity gap back along the inclusion of a neutral group.
The right-action convention determines the order of the quotient. -/
theorem PreservesFibers.local_cosets {C : Type*} [Group C] [TopologicalSpace C]
    [IsTopologicalGroup C] (h : R.PreservesFibers q) {j : C →* G} (hj : Continuous j)
    (hgap : ∀ᶠ g in 𝓝 (1 : G), q (R.act g x) = q x ↔ g ∈ N) :
    ∀ᶠ p : C × C in 𝓝 (1, 1),
      q (R.act (j p.1) x) = q (R.act (j p.2) x) ↔ p.2 / p.1 ∈ N.comap j := by
  have ht : Tendsto (fun p : C × C ↦ j (p.2 / p.1)) (𝓝 (1, 1)) (𝓝 1) := by
    have hc : Continuous (fun p : C × C ↦ j (p.2 / p.1)) :=
      hj.comp (continuous_snd.div' continuous_fst)
    simpa only [div_self', map_one] using hc.tendsto (1, 1)
  filter_upwards [ht.eventually hgap] with p hp
  change _ ↔ j (p.2 / p.1) ∈ N
  rw [← hp, map_div, div_eq_mul_inv, R.mul]
  constructor
  · intro he
    simpa only [← R.mul, mul_inv_cancel, R.one] using h he.symm (j p.1)⁻¹
  · intro he
    simpa only [← R.mul, mul_assoc, inv_mul_cancel, mul_one] using h he.symm (j p.1)

end SmoothDynamics.RankOne.RightTranslations
