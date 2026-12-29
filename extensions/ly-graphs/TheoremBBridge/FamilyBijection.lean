import TheoremBBridge.FamilyUnique
import TheoremBBridge.FamilySeriesLift
import TheoremBBridge.FamilyBaseLeaf

/-!
# The entire projective fast leaf over a Fourier section

At every center and every cutoff from the largest vertical rate up to
the expanding base rate, the projection is bijective and its inverse
is the explicit series lift. The upper endpoint is excluded.
-/

open Set Filter Topology Real
open scoped LedrappierYoung.CatModel
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective

namespace LedrappierYoung.Fourier
noncomputable section

variable (d : Data) {a b τ : ℝ}

/-- The entire fast leaf admits the same continuous parameter as the base leaf. -/
theorem fast_leaf_translated (ha : 1 < a) (hab : a < b) (hb : b < d.l) (i : Bool)
    (hτ : log b ≤ τ) (hl : τ < log d.l) (x : X) :
    let c := if i then b else a
    FastLeaf (extension d ha (ha.trans hab) i).toEquiv τ (lift d i c x) =
      range (translated d i c x) := by
  have hc : (if i then b else a) < d.l := by cases i; exact hab.trans hb; exact hb
  have h := translated_fast d ha (ha.trans hab) i hc hl x
  refine Set.ext fun z => ⟨fun hz => ?_,?_⟩
  · have hy := project_fast d ha (ha.trans hab) i hz
    obtain ⟨t,ht⟩ := base_fast_subset d ((log_pos (ha.trans hab)).le.trans hτ) hy
    exact ⟨t,unique_projection d ha hab i hτ x (h t) hz ht⟩
  · rintro ⟨t,rfl⟩
    exact h t

/-- No exceptional centers or exceptional projective partners are removed. -/
theorem bijective_projection (ha : 1 < a) (hab : a < b) (hb : b < d.l) (i : Bool)
    (hτ : log b ≤ τ) (hl : τ < log d.l) (x : X) :
    let c := if i then b else a
    BijOn Prod.fst (FastLeaf (extension d ha (ha.trans hab) i).toEquiv τ (lift d i c x))
      (FastLeaf (base d.A).toEquiv τ x) := by
  refine ⟨fun _ hz => project_fast d ha (ha.trans hab) i hz,
    unique_projection d ha hab i hτ x,?_⟩
  intro y hy
  obtain ⟨t,rfl⟩ := base_fast_subset d ((log_pos (ha.trans hab)).le.trans hτ) hy
  have hc : (if i then b else a) < d.l := by cases i; exact hab.trans hb; exact hb
  exact ⟨_,translated_fast d ha (ha.trans hab) i hc hl x t,rfl⟩

/-- Fast tracking of the invariant section is equivalent to the scalar series identity. -/
theorem fast_iff_translation (ha : 1 < a) (hab : a < b) (hb : b < d.l) (i : Bool)
    (hτ : log b ≤ τ) (hl : τ < log d.l) (x : X) (t : ℝ) :
    let c := if i then b else a
    lift d i c (orbit d.v t x) ∈
      FastLeaf (extension d ha (ha.trans hab) i).toEquiv τ (lift d i c x) ↔
      value d c (orbit d.v t x) - value d c x = translation d c x t := by
  let c := if i then b else a
  have hc : c < d.l := by cases i; exact hab.trans hb; exact hb
  have ht := translated_fast d ha (ha.trans hab) i hc hl x t
  constructor
  · intro h
    have he : lift d i c (orbit d.v t x) = translated d i c x t :=
      unique_projection d ha hab i hτ x h ht rfl
    have he' := congrArg (fun z : X × Plane => coords z.2) he
    simp only [lift,translated,coords_embed] at he'
    have hd := dist_axis i (value d c (orbit d.v t x)) (value d c x + translation d c x t)
    rw [he',dist_self,eq_comm,abs_eq_zero] at hd
    change value d c (orbit d.v t x) - value d c x = translation d c x t
    linarith only [hd]
  · intro h
    have he : lift d i c (orbit d.v t x) = translated d i c x t := by
      change value d c (orbit d.v t x) - value d c x = translation d c x t at h
      unfold lift translated
      rw [← h,add_sub_cancel]
    exact he.symm ▸ ht

end
end LedrappierYoung.Fourier
