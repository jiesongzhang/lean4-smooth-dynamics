import PesinBridge.GapSequence

/-!
# Finite separated centers for continuous symmetric comparison functions

An orbitwise comparison need not satisfy the triangle inequality.
Compactness still makes every separated family finite because continuity
at the diagonal supplies a cover by sets of small pairwise discrepancy.
-/

open Set Filter Topology

namespace SmoothDynamics.Pesin

/-- A compact set admits finite strictly separated centers covering it
at the same closed radius. No triangle inequality or positivity away
from the diagonal is required. -/
theorem exists_separated_centers {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsCompact C) (d : X → X → ℝ) (h : ContinuousOn (Function.uncurry d) (C ×ˢ C))
    (hself : ∀ x ∈ C, d x x = 0) (hsymm : ∀ x ∈ C, ∀ y ∈ C, d x y = d y x)
    {r : ℝ} (hr : 0 < r) :
    ∃ (N : ℕ) (z : Fin N → X), (∀ i, z i ∈ C) ∧
      (∀ i j, i ≠ j → r < d (z i) (z j)) ∧ ∀ x ∈ C, ∃ i, d (z i) x ≤ r := by
  classical
  let P := {Z : Set X | Z ⊆ C ∧ Z.Pairwise (fun x y => r < d x y)}
  obtain ⟨Z, hz⟩ : ∃ Z, Maximal (fun A => A ∈ P) Z := by
    apply zorn_subset P
    intro s hs hc
    exact ⟨⋃₀ s, ⟨sUnion_subset fun A hA => (hs hA).1,
      (pairwise_sUnion hc.directedOn).mpr fun A hA => (hs hA).2⟩,
      fun A hA => subset_sUnion_of_mem hA⟩
  obtain ⟨hsub, hsep⟩ := hz.prop
  have hcover (x : X) (hx : x ∈ C) : ∃ z ∈ Z, d z x ≤ r := by
    by_contra! hn
    have hi : insert x Z ∈ P := by
      refine ⟨insert_subset hx hsub, hsep.insert fun z hZ _ => ⟨?_, hn z hZ⟩⟩
      rw [hsymm x hx z (hsub hZ)]
      exact hn z hZ
    have hmem : x ∈ Z := hz.le_of_ge hi (subset_insert x Z) (mem_insert _ _)
    exact (hn x hmem).not_ge ((hself _ hx).le.trans hr.le)
  have hloc (x : X) (hx : x ∈ C) :
      ∃ U ∈ 𝓝[C] x, U ×ˢ U ⊆ {p : X × X | d p.1 p.2 < r} := by
    have hd : {p : X × X | d p.1 p.2 < r} ∈ 𝓝[C ×ˢ C] (x, x) :=
      (h (x,x) ⟨hx, hx⟩).tendsto.eventually_lt_const ((hself x hx).trans_lt hr)
    rw [nhdsWithin_prod_eq] at hd
    exact mem_prod_self_iff.mp hd
  choose! U hU hs using hloc
  obtain ⟨s, hsc, hcov⟩ := hC.elim_nhdsWithin_subcover U hU
  have hfin (x : X) (hx : x ∈ s) : (Z ∩ U x).Finite := by
    apply Set.Subsingleton.finite
    intro y hy z hz
    by_contra hne
    exact (hsep hy.1 hz.1 hne).not_ge
      (show d y z < r from hs x (hsc x hx) (show (y,z) ∈ U x ×ˢ U x from ⟨hy.2, hz.2⟩)).le
  have hZ : Z.Finite := by
    apply (s.finite_toSet.biUnion hfin).subset
    intro z hz
    obtain ⟨x, hx, hu⟩ := mem_iUnion₂.mp (hcov (hsub hz))
    exact mem_iUnion₂.mpr ⟨x, hx, hz, hu⟩
  let := hZ.fintype
  let e := (Fintype.equivFin Z).symm
  refine ⟨Fintype.card Z, fun i => e i, fun i => hsub (e i).property, ?_, ?_⟩
  · intro i j hij
    exact hsep (e i).property (e j).property (fun he => hij (e.injective (Subtype.ext he)))
  · intro x hx
    obtain ⟨z, hz, hd⟩ := hcover x hx
    obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
    exact ⟨i, by simpa only [hi] using hd⟩

end SmoothDynamics.Pesin
