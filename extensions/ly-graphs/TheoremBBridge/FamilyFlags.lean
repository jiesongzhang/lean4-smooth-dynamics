import TheoremBBridge.FamilyFiberRates

/-!
# Complete fast-leaf description up to the expanding rate

The base line determines the horizontal parameter t. Relative to its
series lift, exactly the vertical coordinates with log multiplier
strictly larger than the threshold remain free.
-/

open Set Filter Topology Real Manifold
open scoped ContDiff Manifold
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open InvariantGraphs.ExampleVertical
open LedrappierYoung.CatModel

namespace LedrappierYoung.Fourier
noncomputable section

variable (d : Data) {a b c τ : ℝ}

theorem affine_of_fast (ha : 1 < a) (hb : 1 < b) (i : Bool) (hτ : 0 ≤ τ)
    {x : X} {z : X × Plane}
    (hz : z ∈ FastLeaf (extension d ha hb i).toEquiv τ (lift d i (if i then b else a) x)) :
    z.2 ∈ range embed := by
  obtain ⟨_,_,h⟩ := Fourier.chart_tail d ha hb i hτ
  obtain ⟨n,v,_,hv⟩ := (h x z hz).exists
  let F := extension d ha hb i
  have he : ((F.symm^[n] z).1, embed v) = F.symm^[n] z := Prod.ext rfl hv
  have hi := congrArg F^[n] he
  rw [(Function.LeftInverse.iterate F.apply_symm_apply n) z] at hi
  unfold F extension at hi
  rw [skew_iterate_embed] at hi
  exact ⟨_,congrArg Prod.snd hi⟩

/-- Classification includes arbitrary projective partners and both critical cuts. -/
theorem fast_leaf_iff (ha : 1 < a) (hb : 1 < b) (i : Bool)
    (hc : (if i then b else a) < d.l) (hτ : 0 ≤ τ) (hl : τ < log d.l)
    (x : X) (z : X × Plane) :
    let c := if i then b else a
    z ∈ FastLeaf (extension d ha hb i).toEquiv τ (lift d i c x) ↔
      ∃ t w, Allowed a b τ w ∧ z = point d i c x t w := by
  let c := if i then b else a
  constructor
  · intro hz
    obtain ⟨t,ht⟩ := base_fast_subset d hτ (Fourier.project_fast d ha hb i hz)
    obtain ⟨v,hv⟩ := affine_of_fast d ha hb i hτ hz
    let w := v - axis i (value d c x + translation d c x t)
    have he : z = point d i c x t w := by
      apply Prod.ext ht.symm
      simp only [point,w,add_sub_cancel,hv]
    refine ⟨t,w,(point_fast_iff d ha hb i hc hl x t w).mp ?_,he⟩
    rwa [← he]
  rintro ⟨t,w,hw,rfl⟩
  exact (point_fast_iff d ha hb i hc hl x t w).mpr hw

/-- Containment of the image of the base leaf has a different threshold
for the two sections. -/
theorem section_threshold (i : Bool) (hc : 1 < c) (hl : c < d.l)
    {F : X × Plane ≃ₜ X × Plane}
    (hi : ∀ x, F (lift d i c x) = lift d i c (base d.A x))
    (hτ : 0 ≤ τ) (ht : τ < log d.l) (x : X) :
    lift d i c '' FastLeaf (base d.A).toEquiv τ x ⊆ FastLeaf F.toEquiv τ (lift d i c x) ↔
      τ < log c := by
  constructor
  · intro hs
    obtain ⟨t,_,_,h⟩ := close_pair d i hc hl hi x one_pos
    exact lt_of_not_ge fun hτ' => h τ hτ' (hs ⟨_,base_line_fast d ht x t,rfl⟩)
  rintro hs _ ⟨y,hy,rfl⟩
  obtain ⟨t,rfl⟩ := base_fast_subset d hτ hy
  exact slow_pair d i hc hl hi hs x t

theorem projection_iff (ha : 1 < a) (hab : a < b) (hb : b < d.l) (i : Bool)
    (hl : τ < log d.l) (x : X) :
    let c := if i then b else a
    BijOn Prod.fst (FastLeaf (extension d ha (ha.trans hab) i).toEquiv τ (lift d i c x))
      (FastLeaf (base d.A).toEquiv τ x) ↔ log b ≤ τ := by
  let c := if i then b else a
  have hc : c < d.l := by cases i; exact hab.trans hb; exact hb
  refine ⟨fun h => le_of_not_gt (fun he => ?_),
    fun hτ => Fourier.bijective_projection d ha hab hb i hτ hl x⟩
  have hw : Allowed a b τ (0,1) := ⟨fun _ => rfl,fun h' => (he.not_ge h').elim⟩
  have h₁ := (point_fast_iff d ha (ha.trans hab) i hc hl x 0 _).mpr hw
  have h₂ := translated_fast d ha (ha.trans hab) i hc hl x 0
  have hne := h.2.1 h₁ h₂ rfl
  have hu := congrArg (fun z => coords z.2) hne
  simp only [point,translated,coords_embed] at hu
  simpa using congrArg Prod.snd hu

end
end LedrappierYoung.Fourier
