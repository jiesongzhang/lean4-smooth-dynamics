import PesinBridge.BoxCoordinates

/-!
# Holonomy between sections of a compact plaque box

A reference label determines a unique plaque over the full window.
Compactness gives joint continuity in the destination level and the label,
even when several centers represent the same plaque.
-/

open Set MeasureTheory
open scoped Classical

namespace InvariantGraphs.FastBox

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)

variable {X : Type} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {f : X ≃ X} {t : ℝ} {k du : ℕ}
    (b : FastBox μ f t k du) {s u : E(du)}

/-- Holonomy along the plaques, extended by zero off the compact domain. -/
noncomputable def holonomy (s u : E(du)) (z : E(k-du)) : E(k-du) :=
  if hz : (u, z) ∈ b.B ×ˢ (b.label s '' b.A) then b.label u hz.2.choose else 0

theorem holonomy_label (hs : s ∈ b.B) (hu : u ∈ b.B) {x : X} (hx : x ∈ b.A) :
    b.holonomy s u (b.label s x) = b.label u x := by
  have hp : (u, b.label s x) ∈ b.B ×ˢ (b.label s '' b.A) := ⟨hu, x, hx, rfl⟩
  rw [holonomy, dite_eq_left hp]
  exact congrArg b.ρ (b.partner_eq hs hp.2.choose_spec.1 hx hp.2.choose_spec.2 u hu)

/-- Joint continuity follows by projecting compact inverse images on the
center block times the window. -/
theorem cont_holonomy (hs : s ∈ b.B) :
    ContinuousOn (fun p : E(du) × E(k-du) => b.holonomy s p.1 p.2)
      (b.B ×ˢ (b.label s '' b.A)) := by
  have hc : ContinuousOn (fun p : X × E(du) => b.label p.2 p.1) (b.A ×ˢ b.B) :=
    b.cont_ρ_D.comp b.cont (fun p hp => (b.maps p.1 hp.1 p.2 hp.2).1.1)
  have he : ContinuousOn (fun p : X × E(du) => (p.2, b.label s p.1)) (b.A ×ˢ b.B) :=
    continuous_snd.continuousOn.prodMk
      ((b.cont_label hs).comp continuous_fst.continuousOn (fun _ hp => hp.1))
  apply continuousOn_iff_isClosed.mpr
  intro F hF
  have hK := b.compactA.prod b.compactB
  have hL := hK.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hK.isClosed hF)
    inter_subset_left
  refine ⟨_, (hL.image_of_continuousOn (he.mono inter_subset_left)).isClosed, ?_⟩
  ext ⟨v,z⟩
  constructor
  · rintro ⟨hz, hp⟩
    obtain ⟨hv, x, hx, rfl⟩ := hp
    refine ⟨⟨(x,v), ⟨⟨hx, hv⟩, ?_⟩, rfl⟩, hv, x, hx, rfl⟩
    change b.label v x ∈ F
    rw [← b.holonomy_label hs hv hx]
    exact hz
  · rintro ⟨⟨⟨x,w⟩, ⟨⟨hx, hw⟩, hF'⟩, heq⟩, hp⟩
    refine ⟨?_, hp⟩
    rw [← heq]
    change b.holonomy s w (b.label s x) ∈ F
    rw [b.holonomy_label hs hw hx]
    exact hF'

theorem measurable_holonomy (hs : s ∈ b.B) :
    Measurable (fun p : E(du) × E(k-du) => b.holonomy s p.1 p.2) := by
  let W := b.B ×ˢ (b.label s '' b.A)
  have hW : MeasurableSet W :=
    (b.compactB.prod (b.compactA.image_of_continuousOn (b.cont_label hs))).measurableSet
  have he : (fun p : E(du) × E(k-du) => b.holonomy s p.1 p.2) =
      W.piecewise (fun p => b.holonomy s p.1 p.2) (fun _ => 0) := by
    funext p
    by_cases hp : p ∈ W
    · rw [piecewise_eq_of_mem _ _ _ hp]
    · rw [piecewise_eq_of_notMem _ _ _ hp, holonomy, dite_eq_right hp]
  rw [he]
  exact (b.cont_holonomy hs).measurable_piecewise continuousOn_const hW

theorem holonomy_mapsTo (hs : s ∈ b.B) (hu : u ∈ b.B) :
    MapsTo (b.holonomy s u) (b.label s '' b.A) (b.label u '' b.A) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x, hx, (b.holonomy_label hs hu hx).symm⟩

theorem holonomy_leftInvOn (hs : s ∈ b.B) (hu : u ∈ b.B) :
    LeftInvOn (b.holonomy u s) (b.holonomy s u) (b.label s '' b.A) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [b.holonomy_label hs hu hx, b.holonomy_label hu hs hx]

theorem cont_holonomy_level (hs : s ∈ b.B) (hu : u ∈ b.B) :
    ContinuousOn (b.holonomy s u) (b.label s '' b.A) :=
  (b.cont_holonomy hs).comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hz => ⟨hu, hz⟩)

/-- The plaque labels on any two levels in the window are homeomorphic. -/
noncomputable def holonomyHomeomorph (hs : s ∈ b.B) (hu : u ∈ b.B) :
    (b.label s '' b.A) ≃ₜ (b.label u '' b.A) where
  toFun := (b.holonomy_mapsTo hs hu).restrict _ _ _
  invFun := (b.holonomy_mapsTo hu hs).restrict _ _ _
  left_inv z := Subtype.ext (b.holonomy_leftInvOn hs hu z.property)
  right_inv z := Subtype.ext (b.holonomy_leftInvOn hu hs z.property)
  continuous_toFun := (b.cont_holonomy_level hs hu).domRestrict.subtype_mk _
  continuous_invFun := (b.cont_holonomy_level hu hs).domRestrict.subtype_mk _

/-- On levels containing centers, holonomy recovers their original
transverse coordinates. On all other levels the test set is empty. -/
theorem holonomy_spec (hs : s ∈ b.B) :
    (∀ u, Measurable (b.holonomy s u)) ∧
    (∀ u, ContinuousOn (b.holonomy s u) (b.label s '' (b.A ∩ b.π ⁻¹' {u}))) ∧
    (∀ u, ∀ x ∈ b.A ∩ b.π ⁻¹' {u}, b.holonomy s u (b.label s x) = b.ρ x) := by
  refine ⟨fun u =>
    (b.measurable_holonomy hs).comp (measurable_const.prodMk measurable_id), ?_, ?_⟩
  · intro v
    exact (b.cont_holonomy hs).comp (continuous_const.prodMk continuous_id).continuousOn
      (by
        rintro _ ⟨x, ⟨hx, hv⟩, rfl⟩
        exact ⟨(show b.π x = v from hv) ▸ interior_subset (b.window x hx), x, hx, rfl⟩)
  · rintro v x ⟨hx, hv⟩
    change b.π x = v at hv
    subst v
    rw [b.holonomy_label hs (interior_subset (b.window x hx)) hx, label, b.center x hx]

end InvariantGraphs.FastBox
