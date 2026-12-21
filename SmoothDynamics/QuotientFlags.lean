/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Projection of two-sided splittings

Consider a surjective linear map at a common regular point of two cocycles.
Use the same index set for both splittings, filling in missing spaces by zero.
If projection preserves the forward and backward slow flags, it is onto
on every exponent space, with kernel the corresponding vertical part.
The proof does not require a separate lifting hypothesis at each exponent.

The growth estimates identifying the two slow flags with sums of exponent spaces
are analytic inputs. All results below concern the linear algebra after this step.
-/

@[expose] public section

open Module

namespace SmoothDynamics.QuotientFlags

variable {K E B ι : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    [AddCommGroup B] [Module K B]
    {U : ι → Submodule K E} {V : ι → Submodule K B} {p : E →ₗ[K] B}

/-- Sum of the spaces whose indices belong to a chosen set. -/
noncomputable def band (U : ι → Submodule K E) (s : Set ι) : Submodule K E :=
  ⨆ i ∈ s, U i

theorem band_mono (U : ι → Submodule K E) {s t : Set ι} (h : s ⊆ t) :
    band U s ≤ band U t :=
  biSup_mono h

/-- In an independent family, intersections of partial sums detect precisely the
common indices. The index set need not be finite. -/
theorem band_inf_band (hU : iSupIndep U) (s t : Set ι) :
    band U s ⊓ band U t = band U (s ∩ t) := by
  have hsplit : band U s ≤ band U (s ∩ t) ⊔ band U (s \ t) := by
    refine iSup₂_le fun i hi ↦ ?_
    by_cases ht : i ∈ t
    · exact (le_biSup U (show i ∈ s ∩ t from ⟨hi, ht⟩)).trans le_sup_left
    · exact (le_biSup U (show i ∈ s \ t from ⟨hi, ht⟩)).trans le_sup_right
  have hd : Disjoint (band U (s \ t)) (band U t) :=
    hU.disjoint_biSup_biSup Set.disjoint_sdiff_left
  have hsub := band_mono U (Set.inter_subset_right (s := s) (t := t))
  refine le_antisymm ((inf_le_inf_right _ hsplit).trans ?_)
    (le_inf (band_mono U Set.inter_subset_left) hsub)
  rw [sup_inf_assoc_of_le _ hsub, hd.eq_bot, sup_bot_eq]

/-- Surjectivity and independence upgrade inclusions of homogeneous components
to equalities. Independence of the source family is not required. -/
theorem map_eq_of_le (hp : Function.Surjective p) (hU : iSup U = ⊤)
    (hV : iSupIndep V) (h : ∀ i, (U i).map p ≤ V i) :
    ∀ i, (U i).map p = V i := by
  have htop : (⨆ i, (U i).map p) = ⊤ := by
    rw [← Submodule.map_iSup, hU, Submodule.map_top, LinearMap.range_eq_top.mpr hp]
  exact congrFun ((hV.le_iff_eq_of_iSup_eq_top htop).mp h)

/-- The forward flag at a rate contains all smaller rates. The backward flag
contains all larger ones. A surjection respecting both is onto at every rate. -/
theorem map_eq_of_two_flags [PartialOrder ι] (hp : Function.Surjective p)
    (hU : iSup U = ⊤) (hV : iSupIndep V)
    (hf : ∀ i, (band U (Set.Iic i)).map p ≤ band V (Set.Iic i))
    (hb : ∀ i, (band U (Set.Ici i)).map p ≤ band V (Set.Ici i)) :
    ∀ i, (U i).map p = V i := by
  apply map_eq_of_le hp hU hV
  intro i
  have h₁ : U i ≤ band U (Set.Iic i) := le_biSup U Set.self_mem_Iic
  have h₂ : U i ≤ band U (Set.Ici i) := le_biSup U Set.self_mem_Ici
  have h := le_inf ((Submodule.map_mono h₁).trans (hf i))
    ((Submodule.map_mono h₂).trans (hb i))
  rw [band_inf_band hV, Set.Iic_inter_Ici] at h
  simpa [band] using h

/-- Images of all partial sums are computed with the same set of rates. -/
theorem map_band (hm : ∀ i, (U i).map p = V i) (s : Set ι) :
    (band U s).map p = band V s := by
  simp only [band, Submodule.map_iSup, hm]

/-- Missing rates on the total space cannot occur on the base. -/
theorem support_subset (hm : ∀ i, (U i).map p = V i) :
    {i | V i ≠ ⊥} ⊆ {i | U i ≠ ⊥} := by
  intro i hi h
  exact hi (by rw [← hm, h, Submodule.map_bot])

/-- The rate support of the total splitting is the union of the base and
vertical supports. This statement does not require finite dimension. -/
theorem support_eq_union (hm : ∀ i, (U i).map p = V i) :
    {i | U i ≠ ⊥} = {i | V i ≠ ⊥} ∪ {i | U i ⊓ LinearMap.ker p ≠ ⊥} := by
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · intro hi
    by_cases hv : V i = ⊥
    · have hk : U i ≤ LinearMap.ker p := by
        intro x hx
        have hx' : p x ∈ (U i).map p := Submodule.mem_map_of_mem hx
        rwa [hm, hv, Submodule.mem_bot, ← LinearMap.mem_ker] at hx'
      exact Or.inr (by rwa [inf_of_le_left hk])
    · exact Or.inl hv
  · rintro (h | h)
    · exact support_subset hm (a := i) h
    · exact fun he ↦ h (by rw [he, bot_inf_eq])

/-- If the images are independent, a sum belongs to the kernel exactly when
each of its summands does. -/
theorem iSup_inf_ker (h : iSupIndep fun i ↦ (U i).map p) :
    (⨆ i, U i) ⊓ LinearMap.ker p = ⨆ i, U i ⊓ LinearMap.ker p := by
  refine le_antisymm ?_ (iSup_le fun i ↦ inf_le_inf (le_iSup U i) le_rfl)
  intro x hx
  obtain ⟨f, hf, he⟩ := (Submodule.mem_iSup_iff_exists_finsupp U x).mp hx.1
  have hz : ∑ i ∈ f.support, p (f i) = 0 := by
    rw [← map_sum]
    simpa only [← he, Finsupp.sum] using LinearMap.mem_ker.mp hx.2
  have hv := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp h f.support
    (fun i ↦ p (f i)) (fun i _ ↦ Submodule.mem_map_of_mem (hf i)) hz
  rw [← he, Finsupp.sum]
  exact Submodule.sum_mem _ fun i hi ↦
    Submodule.mem_iSup_of_mem i ⟨hf i, LinearMap.mem_ker.mpr (hv i hi)⟩

/-- The vertical filtration is the sum of the vertical parts of individual
exponent spaces, including when the band meets the vertical spectrum. -/
theorem band_inf_ker (hV : iSupIndep V) (hm : ∀ i, (U i).map p = V i) (s : Set ι) :
    band U s ⊓ LinearMap.ker p = band (fun i ↦ U i ⊓ LinearMap.ker p) s := by
  have h : iSupIndep (fun i : s ↦ (U i).map p) := by
    simp only [hm]
    exact hV.comp Subtype.coe_injective
  simpa only [band, iSup_subtype] using iSup_inf_ker (U := fun i : s ↦ U i) (p := p) h

/-- Projection is an actual linear equivalence on every band with no vertical
component. In the fast-manifold application take `s = Set.Ici a` with `a > b`. -/
noncomputable def bandEquiv (hV : iSupIndep V) (hm : ∀ i, (U i).map p = V i)
    (s : Set ι) (hv : ∀ i ∈ s, Disjoint (U i) (LinearMap.ker p)) :
    band U s ≃ₗ[K] band V s := by
  have he := map_band hm s
  have hd : Disjoint (band U s) (LinearMap.ker p) := by
    rw [disjoint_iff, band_inf_ker hV hm, band]
    exact iSup₂_eq_bot.mpr fun i hi ↦ (hv i hi).eq_bot
  have hmem : ∀ x ∈ band U s, p x ∈ band V s := fun x hx ↦
    he ▸ Submodule.mem_map_of_mem hx
  refine LinearEquiv.ofBijective (p.restrict hmem)
    ⟨(LinearMap.injective_restrict_iff hmem).mpr hd, ?_⟩
  intro y
  obtain ⟨x, hx, heq⟩ := (show y.val ∈ (band U s).map p by rw [he]; exact y.property)
  exact ⟨⟨x, hx⟩, Subtype.ext heq⟩

@[simp]
theorem bandEquiv_apply (hV : iSupIndep V) (hm : ∀ i, (U i).map p = V i)
    (s : Set ι) (hv : ∀ i ∈ s, Disjoint (U i) (LinearMap.ker p)) (x : band U s) :
    (bandEquiv hV hm s hv x : B) = p x := rfl

section Fast
variable [PartialOrder ι] {a b : ι}

/-- Above an upper bound for vertical growth, projection is an isomorphism of
fast sums. The two flag inclusions suffice, without assuming any rate lifts. -/
noncomputable def fastEquiv (hp : Function.Surjective p) (hU : iSup U = ⊤)
    (hi : iSupIndep U) (hV : iSupIndep V)
    (hf : ∀ i, (band U (Set.Iic i)).map p ≤ band V (Set.Iic i))
    (hb : ∀ i, (band U (Set.Ici i)).map p ≤ band V (Set.Ici i))
    (hk : LinearMap.ker p ≤ band U (Set.Iic b)) (hba : b < a) :
    band U (Set.Ici a) ≃ₗ[K] band V (Set.Ici a) :=
  bandEquiv hV (map_eq_of_two_flags hp hU hV hf hb) (Set.Ici a) fun _ hia ↦
    (hi.disjoint_biSup_biSup (Set.Ici_disjoint_Iic.mpr hba.not_ge)).mono
      (le_biSup U hia) hk

@[simp]
theorem fastEquiv_apply (hp : Function.Surjective p) (hU : iSup U = ⊤)
    (hi : iSupIndep U) (hV : iSupIndep V)
    (hf : ∀ i, (band U (Set.Iic i)).map p ≤ band V (Set.Iic i))
    (hb : ∀ i, (band U (Set.Ici i)).map p ≤ band V (Set.Ici i))
    (hk : LinearMap.ker p ≤ band U (Set.Iic b)) (hba : b < a) (x : band U (Set.Ici a)) :
    (fastEquiv hp hU hi hV hf hb hk hba x : B) = p x := rfl

end Fast

variable [FiniteDimensional K E]

private theorem finrank_eq_add (p : E →ₗ[K] B) (W : Submodule K E) :
    finrank K W = finrank K (W.map p) + finrank K (W ⊓ LinearMap.ker p : Submodule K E) := by
  have h := (p.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← W.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  exact h.symm

/-- At a single rate the total multiplicity is the sum of the base multiplicity
and the vertical multiplicity, also for rates occurring on both sides. -/
theorem multiplicity (hm : ∀ i, (U i).map p = V i) (i : ι) :
    finrank K (U i) = finrank K (V i) + finrank K (U i ⊓ LinearMap.ker p : Submodule K E) := by
  rw [← hm i]
  exact finrank_eq_add p (U i)

/-- Additivity of dimension jumps between any two nested levels of a filtration.
This works even when the vertical dimension changes across the level. -/
theorem jump_add (p : E →ₗ[K] B) {L H : Submodule K E} (h : L ≤ H) :
    finrank K H - finrank K L =
      (finrank K (H.map p) - finrank K (L.map p)) +
      (finrank K (H ⊓ LinearMap.ker p : Submodule K E) -
        finrank K (L ⊓ LinearMap.ker p : Submodule K E)) := by
  have h₁ := finrank_eq_add p H
  have h₂ := finrank_eq_add p L
  have hm := Submodule.finrank_mono (Submodule.map_mono (f := p) h)
  have hk := Submodule.finrank_mono (inf_le_inf h (le_refl (LinearMap.ker p)))
  omega

end SmoothDynamics.QuotientFlags
