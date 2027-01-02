/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarsePeriodicRoots
public import SmoothDynamics.RankOne.Checks
public import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.Choose

/-!
# Dense periodic centers on a marked nilmanifold

The argument works simultaneously for all automorphisms preserving
the lattice. In a nilpotent group, changing representatives by lattice
elements sends roots of a given order to roots of one common higher
order. Compact representatives and discreteness therefore give finite
sets of cosets. Density follows by using the logarithms of lattice
elements in each lower central layer.
-/

@[expose] public section

open Function Set Topology
open scoped commutatorElement

namespace SmoothDynamics.RankOne.Coarse

open HomogeneousSpace

variable {G : Type*} [Group G] [TopologicalSpace G]

section Cosets

variable [IsTopologicalGroup G] [LocallyCompactSpace G] (Λ : Subgroup G)
    [CompactSpace (G ⧸ Λ)]

private theorem compact_representatives :
    ∃ C : Set G, IsCompact C ∧ ∀ g : G,
      ∃ y ∈ C, QuotientGroup.mk (s := Λ) g = QuotientGroup.mk y := by
  choose K hc hk using fun x : G ↦ exists_compact_mem_nhds x
  let q : G → G ⧸ Λ := QuotientGroup.mk
  let V := fun x ↦ q '' interior (K x)
  have ho : ∀ x, IsOpen (V x) := fun _ ↦ QuotientGroup.isOpenMap_coe _ isOpen_interior
  have hu : univ ⊆ ⋃ x, V x := by
    intro z _
    obtain ⟨x, rfl⟩ := (QuotientGroup.isQuotientMap_mk Λ).surjective z
    exact mem_iUnion.mpr ⟨x, x, mem_interior_iff_mem_nhds.mpr (hk x), rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V ho hu
  refine ⟨⋃ x ∈ s, K x, s.isCompact_biUnion (fun x _ ↦ hc x), ?_⟩
  intro g
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hs (mem_univ (q g)))
  obtain ⟨his, y, hy, he⟩ := mem_iUnion.mp hi
  exact ⟨y, mem_iUnion₂.mpr ⟨i, his, interior_subset hy⟩, he.symm⟩

/-- The cosets with a representative of a given denominator form a
finite set, without any normality assumption on the lattice. -/
theorem finite_root_cosets [Group.IsNilpotent G] [T2Space G] [DiscreteTopology Λ]
    (hp : ∀ k : ℕ, 0 < k → Injective (fun x : G ↦ x ^ k)) {n : ℕ} (hn : 0 < n) :
    (QuotientGroup.mk '' {x : G | x ^ n ∈ Λ} : Set (G ⧸ Λ)).Finite := by
  obtain ⟨C, hc, hr⟩ := compact_representatives Λ
  obtain ⟨k, hk, hmul⟩ := uniform_product_power Λ hn Nat.one_pos
  let p : G → G := fun x ↦ x ^ k
  have hd : IsDiscrete (Λ : Set G) := SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance
  have hf : (p '' C ∩ (Λ : Set G)).Finite :=
    ((hc.image (continuous_id.pow k)).inter_right Subgroup.isClosed_of_discreteTopology).finite
      (hd.mono inter_subset_right)
  have hC : {y ∈ C | p y ∈ Λ}.Finite := by
    apply Set.Finite.of_finite_image (f := p) _ (hp k hk).injOn
    apply hf.subset
    rintro _ ⟨y, ⟨hy, h⟩, rfl⟩
    exact ⟨mem_image_of_mem p hy, h⟩
  apply (hC.image (QuotientGroup.mk (s := Λ))).subset
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, he⟩ := hr x
  have h : (x⁻¹ * y) ^ 1 ∈ Λ := by rw [pow_one]; exact QuotientGroup.eq.mp he
  have hy' := hmul x _ hx h
  rw [mul_inv_cancel_left] at hy'
  exact ⟨y, ⟨hy, hy'⟩, he.symm⟩

end Cosets

section Logarithms

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [TopologicalSpace L] (e : L ≃ₜ G)
    (D : RightTranslations.ExponentialLaws e) (P : RightTranslations.ProductCongruence e)

private theorem add_modulo (I : LieIdeal ℝ L) {x y : L} (h : ⁅x, y⁆ ∈ I) :
    let H := subgroupOfIdeal e D P I
    letI : H.Normal := subgroup_normal e D P I
    let q := QuotientGroup.mk' H
    q (e x) * q (e y) = q (e (x + y)) := by
  intro H q
  have : H.Normal := subgroup_normal e D P I
  obtain ⟨w, hw, he⟩ := P I _ _ h
  obtain ⟨z, hz, hz'⟩ := D.add I (x + y) w hw
  have hq : q (e z) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨z, hz, rfl⟩
  rw [← map_mul, he, hz', map_mul, hq, mul_one]

include D P in
/-- Nilpotence of the group follows from the exponential identities. -/
theorem nilpotent_of_exponential [LieModule.IsNilpotent L L] : Group.IsNilpotent G := by
  have hs (n : ℕ) : (⊤ : Subgroup G).lowerCentralSeries n ≤
      subgroupOfIdeal e D P (LieSubmodule.lcs n (⊤ : LieIdeal ℝ L)) := by
    induction n with
    | zero =>
      intro g _
      obtain ⟨x, rfl⟩ := e.surjective g
      exact ⟨x, LieSubmodule.mem_top _, rfl⟩
    | succ n ih =>
      rw [Subgroup.lowerCentralSeries_succ, LieSubmodule.lcs_succ]
      apply Subgroup.commutator_le.mpr
      intro g hg h _
      obtain ⟨x, hx, rfl⟩ := ih hg
      obtain ⟨y, rfl⟩ := e.surjective h
      let J : LieIdeal ℝ L := ⁅(⊤ : LieIdeal ℝ L), LieSubmodule.lcs n (⊤ : LieIdeal ℝ L)⁆
      have hyx : ⁅y, x⁆ ∈ J := LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hx
      have hxy : ⁅x, y⁆ ∈ J := by rw [← lie_skew]; exact J.toSubmodule.neg_mem hyx
      let H := subgroupOfIdeal e D P J
      have : H.Normal := subgroup_normal e D P J
      let q := QuotientGroup.mk' H
      suffices q ⁅e x, e y⁆ = 1 from (QuotientGroup.eq_one_iff _).mp this
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm,
        add_modulo e D P J hxy, add_modulo e D P J hyx, add_comm]
  obtain ⟨N, hn⟩ := LieModule.IsNilpotent.nilpotent ℝ L L
  change LieSubmodule.lcs N (⊤ : LieIdeal ℝ L) = ⊥ at hn
  refine Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨N, eq_bot_iff.mpr ?_⟩
  intro g hg
  obtain ⟨x, hx, rfl⟩ := hs N hg
  rw [hn] at hx
  change x ∈ (⊥ : LieIdeal ℝ L) at hx
  have hx0 : x = 0 := (LieSubmodule.mem_bot _).mp hx
  rw [hx0, D.zero]
  exact Subgroup.one_mem _

include D P in
theorem injective_power_of_exponential (k : ℕ) (hk : 0 < k) :
    Injective (fun x : G ↦ x ^ k) := by
  have pow (x : L) : e ((k : ℝ) • x) = (e x) ^ k := by
    rw [Nat.cast_smul_eq_nsmul, ← natCast_zsmul, exp_zsmul e D P, zpow_natCast]
  intro x y
  obtain ⟨u, rfl⟩ := e.surjective x
  obtain ⟨v, rfl⟩ := e.surjective y
  intro h
  change (e u) ^ k = (e v) ^ k at h
  rw [← pow, ← pow] at h
  exact congrArg e (smul_right_injective L (Nat.cast_pos.mpr hk : (0 : ℝ) < k).ne'
    (e.injective h))

variable [IsTopologicalGroup G] [ContinuousSMul ℝ L] (Λ : Subgroup G)

include D P in
private theorem real_line [Group.IsNilpotent G] (x : L) (hx : e x ∈ Λ) (a : ℝ) :
    e (a • x) ∈ (rationalHull Λ).topologicalClosure := by
  let R := rationalHull Λ
  apply Rat.denseRange_cast.induction_on (p := fun t : ℝ ↦ e (t • x) ∈ R.topologicalClosure) a
  · exact R.isClosed_topologicalClosure.preimage
      (e.continuous.comp (continuous_id.smul continuous_const))
  intro r
  apply R.le_topologicalClosure
  refine ⟨r.den, r.den_pos, ?_⟩
  have hd : (r.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr r.den_pos : (0 : ℝ) < r.den).ne'
  have h : (r.den : ℤ) • ((r : ℝ) • x) = r.num • x := by
    rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Rat.cast_def,
      mul_comm, div_mul_cancel₀ _ hd, Int.cast_smul_eq_zsmul]
  rw [← zpow_natCast, ← exp_zsmul e D P, h, exp_zsmul e D P]
  exact Λ.zpow_mem hx r.num

variable [T2Space L] [IsTopologicalAddGroup L] [FiniteDimensional ℝ L]
    [LieModule.IsNilpotent L L] [CompactSpace (G ⧸ Λ)]

include D P in
/-- The rational hull is dense. We descend through the lower central
series, so that the error in adding two logarithms is already absorbed.
No additive lattice or rational basis is required. -/
theorem dense_rationalHull [Group.IsNilpotent G] : Dense (rationalHull Λ : Set G) := by
  let R := (rationalHull Λ).topologicalClosure
  obtain ⟨N, hn⟩ := LieModule.IsNilpotent.nilpotent ℝ L L
  change LieSubmodule.lcs N (⊤ : LieIdeal ℝ L) = ⊥ at hn
  have h (n : ℕ) (hN : n ≤ N) (x : L) (hx : x ∈ LieSubmodule.lcs n (⊤ : LieIdeal ℝ L)) :
      e x ∈ R := by
    induction hN using Nat.decreasingInduction generalizing x with
    | self =>
      rw [hn, LieSubmodule.mem_bot] at hx
      rw [hx, D.zero]
      exact R.one_mem
    | of_succ n _ ih =>
      let I := LieSubmodule.lcs n (⊤ : LieIdeal ℝ L)
      let J : LieIdeal ℝ L := ⁅(⊤ : LieIdeal ℝ L), I⁆
      rw [LieSubmodule.lcs_succ] at ih
      have hspan := span_lower_logarithms e D P Λ n
      have hs : x ∈ Submodule.span ℝ {y | e y ∈ Λ ∧ y ∈ I} := by rw [hspan]; exact hx
      suffices ∀ t : ℝ, e (t • x) ∈ R by simpa only [one_smul] using this 1
      clear hx
      induction hs using Submodule.span_induction with
      | mem v hv => exact real_line e D P Λ v hv.1
      | zero =>
        intro t
        rw [smul_zero, D.zero]
        exact R.one_mem
      | smul s v _ hv =>
        intro t
        rw [smul_smul]
        exact hv _
      | add u v _ hv hu' hv' =>
        intro t
        have hvI : v ∈ I := by rw [hspan] at hv; exact hv
        have hb : ⁅t • u, t • v⁆ ∈ J :=
          LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (I.toSubmodule.smul_mem _ hvI)
        obtain ⟨w, hw, he⟩ := P J _ _ hb
        obtain ⟨z, hz, hz'⟩ := D.add J (t • u + t • v) w hw
        have hm := R.mul_mem (hu' t) (hv' t)
        rw [he, hz'] at hm
        rw [smul_add]
        exact (R.mul_mem_cancel_right (ih z hz)).mp hm
  intro g
  obtain ⟨x, rfl⟩ := e.surjective g
  exact h 0 (Nat.zero_le _) x (LieSubmodule.mem_top _)

include D P in
/-- Periodic centers for a marked action. Only forward preservation of
the lattice is needed when the given dynamics is injective. -/
theorem dense_periodic_of_marking [DiscreteTopology Λ]
    {X : Type*} [TopologicalSpace X] (m : (G ⧸ Λ) ≃ₜ X) {F : X → X} (hF : Injective F)
    (U : G →* G) (hU : ∀ x ∈ Λ, U x ∈ Λ)
    (hm : ∀ y, m (QuotientGroup.mk (U y)) = F (m (QuotientGroup.mk y))) :
    Dense (periodicPts F) := by
  have : Group.IsNilpotent G := nilpotent_of_exponential e D P
  let h := e.symm.trans (Module.finBasis ℝ L).equivFun.toContinuousLinearEquiv.toHomeomorph
  have : T2Space G := h.isEmbedding.t2Space
  have : LocallyCompactSpace G := h.isOpenEmbedding.locallyCompactSpace
  let q : G → G ⧸ Λ := QuotientGroup.mk
  have hr : Surjective (m ∘ q) := m.surjective.comp (QuotientGroup.isQuotientMap_mk Λ).surjective
  apply hr.denseRange.dense_of_mapsTo (m.continuous.comp QuotientGroup.continuous_mk)
    (dense_rationalHull e D P Λ)
  rintro x ⟨n, hn, hx⟩
  let S := m '' (q '' {y : G | y ^ n ∈ Λ})
  have hs : S.Finite :=
    (finite_root_cosets Λ (injective_power_of_exponential e D P) hn).image m
  have hS : MapsTo F S S := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨q (U y), ⟨U y, by change U y ^ n ∈ Λ; rw [← map_pow]; exact hU _ hy, rfl⟩, hm y⟩
  let f : S → S := fun u ↦ ⟨F u, hS u.property⟩
  have hf : Injective f := fun _ _ he ↦ Subtype.ext (hF (congrArg Subtype.val he))
  have ht : Semiconj Subtype.val f F := fun _ ↦ rfl
  let := hs.to_subtype
  exact ht.mapsTo_periodicPts (hf.mem_periodicPts ⟨m (q x), q x, ⟨x, hx, rfl⟩, rfl⟩)

end Logarithms

end SmoothDynamics.RankOne.Coarse
