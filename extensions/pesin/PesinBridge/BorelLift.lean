import PesinBridge.Entire

/-!
# A jointly measurable inverse on fast leaves

Encode a pair consisting of the center and a point on its lifted leaf
by the same center and the projection of the point. The pairs form a
Borel set even when no measurable family of leaf charts is given.
-/

open Filter MeasureTheory Set SmoothDynamics.FastLeaves

namespace InvariantGraphs

/-- A Borel family of injective restrictions of a projection has a jointly
measurable inverse on the family of images. The value off the images is
irrelevant. -/
theorem measurable_fiber_inverse {X N Y : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace N] [StandardBorelSpace N]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    {D : X → Set N} {proj : N → Y}
    (hD : MeasurableSet {p : X × N | p.2 ∈ D p.1})
    (hp : Measurable proj) (hinj : ∀ x, InjOn proj (D x)) (φ : X → N) :
    ∃ L : X → Y → N, Measurable (Function.uncurry L) ∧
      ∀ x, ∀ w ∈ D x, L x (proj w) = w := by
  let A := {p : X × N | p.2 ∈ D p.1}
  let : StandardBorelSpace A := hD.standardBorel
  let g : A → X × Y := fun p => (p.val.1, proj p.val.2)
  have hg : Measurable g :=
    (measurable_fst.comp measurable_subtype_coe).prodMk
      (hp.comp (measurable_snd.comp measurable_subtype_coe))
  have hi : Function.Injective g := by
    rintro ⟨⟨x, w⟩, hw⟩ ⟨⟨y, v⟩, hv⟩ he
    change (x, proj w) = (y, proj v) at he
    obtain ⟨rfl, hpwv⟩ := Prod.mk.inj he
    exact Subtype.ext (Prod.ext rfl (hinj x hw hv hpwv))
  have hs : Measurable (fun p : A => p.val.2) :=
    measurable_snd.comp measurable_subtype_coe
  obtain ⟨l, hl, hleft⟩ := (hg.measurableEmbedding hi).exists_measurable_extend hs
    (fun p => ⟨φ p.1⟩)
  exact ⟨fun x y => l (x, y), hl, fun x w hw => congrFun hleft (⟨(x, w), hw⟩ : A)⟩

variable {M N : Type*} [MetricSpace N]
    {f : M ≃ M} {F : N ≃ N} {proj : N → M} {φ : M → N} {t : ℝ}

/-- Extract a Borel conull set of centers and a single Borel map of the
center and base point. Every point on the base leaf has a lift, including
points outside the conull set. -/
theorem measurable_fast_lift
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
    {μ : Measure M} (hpr : Continuous proj) (hm : Measurable φ)
    (hF : Continuous F.symm)
    (hbij : ∀ᵐ x ∂μ, BijOn proj (FastLeaf F t (φ x)) (FastLeaf f t x)) :
    ∃ (Z : Set M) (L : M → M → N), MeasurableSet Z ∧ (∀ᵐ x ∂μ, x ∈ Z) ∧
      Measurable (Function.uncurry L) ∧
      ∀ x ∈ Z, BijOn proj (FastLeaf F t (φ x)) (FastLeaf f t x) ∧
        ∀ y ∈ FastLeaf f t x, L x y ∈ FastLeaf F t (φ x) ∧ proj (L x y) = y := by
  obtain ⟨B, hB, hmeas, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hbij)
  have hb (x : M) (hx : x ∈ Bᶜ) : BijOn proj (FastLeaf F t (φ x)) (FastLeaf f t x) :=
    Classical.byContradiction fun h => hx (hB h)
  let D (x : M) := {w | x ∈ Bᶜ ∧ w ∈ FastLeaf F t (φ x)}
  have hd : MeasurableSet {p : M × N | p.2 ∈ D p.1} := by
    simp only [D, mem_ofPred_eq, fastLeaf_eq]
    exact (hmeas.compl.preimage measurable_fst).inter
      ((measurableSet_relation F t hF).preimage
        ((hm.comp measurable_fst).prodMk measurable_snd))
  have hi (x : M) : InjOn proj (D x) :=
    fun _ hw _ hv => (hb x hw.1).injOn hw.2 hv.2
  obtain ⟨L, hl, hleft⟩ := measurable_fiber_inverse hd hpr.measurable hi φ
  refine ⟨Bᶜ, L, hmeas.compl, ae_iff.mpr (by simpa using hnull), hl, fun x hx =>
    ⟨hb x hx, fun y hy => ?_⟩⟩
  obtain ⟨w, hw, rfl⟩ := (hb x hx).surjOn hy
  rw [hleft x w ⟨hx, hw⟩]
  exact ⟨hw, rfl⟩

/-- On a leaf with injective projection, a section agrees with the inverse
exactly where the section point belongs to the lifted leaf. -/
theorem fast_lift_eq_iff {x y : M} {w : N}
    (hid : Function.LeftInverse proj φ)
    (hi : InjOn proj (FastLeaf F t (φ x)))
    (hw : w ∈ FastLeaf F t (φ x) ∧ proj w = y) :
    w = φ y ↔ φ y ∈ FastLeaf F t (φ x) :=
  ⟨fun h => h ▸ hw.1, fun h => hi hw.1 h (hw.2.trans (hid y).symm)⟩

/-- Inverse maps from two successive good centers intertwine the dynamics.
Only the projection at the second center needs to be injective. -/
theorem fast_lift_covariant {x y : M} {w v : N}
    (hfac : Function.Semiconj proj F f) (hφ : Function.Semiconj φ f F)
    (hi : InjOn proj (FastLeaf F t (φ (f x))))
    (hw : w ∈ FastLeaf F t (φ x) ∧ proj w = y)
    (hv : v ∈ FastLeaf F t (φ (f x)) ∧ proj v = f y) :
    F w = v := by
  apply hi _ hv.1
  · rw [hfac w, hw.2, hv.2]
  · rw [hφ x, fastLeaf_eq, mem_apply_iff, ← fastLeaf_eq]
    exact hw.1

end InvariantGraphs
