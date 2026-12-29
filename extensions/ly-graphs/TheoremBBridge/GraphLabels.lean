import TheoremBBridge.GraphConditional
import LedrappierYoung.PastCover

/-!
# Removing exceptional points from a base atom

A marker is constant on an invariant set of full measure and
distinguishes its exceptional points. Passing to the augmented label
preserves the conditional probabilities and gives literal containment
in fast leaves. This permits the use of any increasing subordinate
label in the conditional lifting statement.
-/

open MeasureTheory MeasurableSpace Filter Set
open InvariantGraphs SmoothDynamics.ConditionalTower SmoothDynamics.ConditionalPlaques
open scoped NNReal

namespace LedrappierYoung

variable {X Y A : Type} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [mA : MeasurableSpace A] [StandardBorelSpace A]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X ≃ᵐ X} {F : Y ≃ᵐ Y}
    {proj : Y → X} {φ : X → Y} {K : ℝ≥0} {t a h : ℝ} {b : X → A}

theorem literal_label (hf : MeasurePreserving f μ μ)
    (H : IncreasingSubordinate μ f.toEquiv t b) :
    ∃ c : X → A × X, Measurable c ∧
      (MeasurableSpace.comap c inferInstance) ≤
        (MeasurableSpace.comap c inferInstance).comap f ∧
      (∀ᵐ x ∂μ, ∀ y, c y = c x → y ∈ FastLeaf f.toEquiv t x) ∧
      (∃ U : Set X, (∀ᵐ x ∂μ, x ∈ U) ∧
        ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ Tube f.toEquiv t r x ∩ U ⊆ {y | c y = c x}) ∧
      (∀ᵐ x ∂μ, law μ b x = law μ c x) ∧
    mA.comap b ≤ (MeasurableSpace.comap c inferInstance) ∧
    ∃ E : Set X, (∀ᵐ x ∂μ, x ∈ E) ∧
      ∀ x ∈ E, ∀ y ∈ E, c y = c x ↔ b y = b x := by
  classical
  obtain ⟨W, hm, hW, hsub⟩ := H.sub
  obtain ⟨E, hE, he, hew, hinv⟩ := invariant_core (T := f.toEquiv) hf (hf.symm f) hm hW
  obtain ⟨x₀, hx₀⟩ := he.exists
  let mark := E.piecewise (fun _ => x₀) id
  let c : X → A × X := fun x => (b x, mark x)
  have hc : Measurable c := H.meas.prodMk (measurable_const.piecewise hE measurable_id)
  have href := Fast.algebra_le H.meas hc (fun _ _ h => congrArg Prod.fst h)
  have om {x} (hx : x ∈ E) : mark x = x₀ := piecewise_eq_of_mem E _ _ hx
  have off {x} (hx : x ∉ E) : mark x = x := piecewise_eq_of_notMem E _ _ hx
  have inE {x y} (hx : x ∈ E) (hh : mark x = mark y) : y ∈ E := by
    by_contra hy
    rw [om hx, off hy] at hh
    exact hy (hh ▸ hx₀)
  have hinc : ∀ x y, b (f x) = b (f y) → b x = b y := by
    intro x y h
    have hpre := H.increasing _ (show MeasurableSet[mA.comap b] (b ⁻¹' {b y}) from
      ⟨{b y}, measurableSet_singleton _, rfl⟩)
    obtain ⟨_, ⟨s, _, rfl⟩, heq⟩ := hpre
    have hy : y ∈ b ⁻¹' {b y} := rfl
    change x ∈ b ⁻¹' {b y}
    rw [← heq] at hy ⊢
    exact show b (f x) ∈ s from h.symm ▸ (show b (f y) ∈ s from hy)
  refine ⟨c, hc, ?_, ?_, ⟨E, he, ?_⟩, ?_, href, E, he, ?_⟩
  · rw [comap_comp]
    refine Fast.algebra_le hc (hc.comp f.measurable) fun x y h => ?_
    obtain ⟨hb, hm'⟩ := Prod.mk.inj (show (b (f x), mark (f x)) = (b (f y), mark (f y)) from h)
    refine Prod.ext (hinc x y hb) ?_
    change mark x = mark y
    by_cases hx : f x ∈ E
    · rw [om ((hinv x).mp hx), om ((hinv y).mp (inE hx hm'))]
    · have hy : f y ∉ E := fun hy => hx (inE hy hm'.symm)
      rw [off hx, off hy] at hm'
      rw [f.injective hm']
  · filter_upwards [he, hsub] with x hx hs y hy
    exact hs.1 y (hew (inE hx (Prod.mk.inj hy).2.symm)) (Prod.mk.inj hy).1
  · filter_upwards [he, hsub] with x hx hs
    obtain ⟨r, hr, hr'⟩ := hs.2
    refine ⟨r, hr, fun y hy => Prod.ext (hr' ⟨hy.1, hew hy.2⟩) ?_⟩
    exact (om hy.2).trans (om hx).symm
  · filter_upwards [he, ae_same_label (μ := μ) H.meas,
      ae_ae_condExpKernel H.meas.comap_le he, ae_inter_fiber (μ := μ) hc href]
      with x hx hb hy hi
    have hu : {y | c y = c x} =ᵐ[law μ b x] univ := by
      filter_upwards [hb, hy] with y hyb hye
      exact iff_of_true (Prod.ext hyb ((om hye).trans (om hx).symm)) (mem_univ _)
    ext s hs
    have hset : s ∩ {y | c y = c x} =ᵐ[law μ b x] s :=
      hu.mono fun _ h => and_iff_left (h.mpr (mem_univ _))
    have hh := hi s hs
    rw [measure_congr hset, measure_congr hu, measure_univ, one_mul] at hh
    exact hh
  · intro x hx y hy
    exact ⟨fun h => (Prod.mk.inj h).1,
      fun h => Prod.ext h ((om hy).trans (om hx).symm)⟩

/-- Equal rates give the same lift for every increasing subordinate
base partition. Its subordination may hold only on a conull set. -/
theorem lifting_of_equal_cut [IsProbabilityMeasure (μ.map φ)]
    (hf : MeasurePreserving f μ μ) (hi : Continuous F.symm)
    (hl : LipschitzWith K proj) (hm : Measurable φ)
    (hid : Function.LeftInverse proj φ) (hfac : Function.Semiconj proj F f)
    (he : Function.Semiconj φ f F) (ht : 0 < t)
    (hb : CutEntropy μ f t a h) (hu : CutEntropy (μ.map φ) F t a h)
    (hbij : ∀ᵐ x ∂μ, BijOn proj (FastLeaf F.toEquiv t (φ x)) (FastLeaf f.toEquiv t x))
    (G : IncreasingSubordinate μ f.toEquiv t b) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂law μ b x, φ y ∈ FastLeaf F.toEquiv t (φ x) := by
  obtain ⟨c, hc, hinc, hs, hin, hlaw, _⟩ := literal_label hf G
  have eq := (comparison_of_section hf hi hl hm hid hfac he ht hb hu hbij hc hinc hs hin).2.1.mp rfl
  filter_upwards [hlaw, eq] with x hx hy
  rwa [hx]

/-- All these partitions use the same Borel lift, which intertwines
the dynamics on entire fast leaves at typical centers. -/
theorem common_measurable_lift [IsProbabilityMeasure (μ.map φ)]
    (hf : MeasurePreserving f μ μ) (hi : Continuous F.symm)
    (hl : LipschitzWith K proj) (hm : Measurable φ)
    (hid : Function.LeftInverse proj φ) (hfac : Function.Semiconj proj F f)
    (he : Function.Semiconj φ f F) (ht : 0 < t)
    (hb : CutEntropy μ f t a h) (hu : CutEntropy (μ.map φ) F t a h)
    (hbij : ∀ᵐ x ∂μ, BijOn proj (FastLeaf F.toEquiv t (φ x)) (FastLeaf f.toEquiv t x)) :
    ∃ L : X → X → Y, Measurable (Function.uncurry L) ∧
      (∀ᵐ x ∂μ, ∀ y ∈ FastLeaf f.toEquiv t x, L x y ∈ FastLeaf F.toEquiv t (φ x) ∧
        proj (L x y) = y ∧ F (L x y) = L (f x) (f y)) ∧
      ∀ {B : Type} [MeasurableSpace B] [StandardBorelSpace B] {b : X → B},
        IncreasingSubordinate μ f.toEquiv t b →
        ∀ᵐ x ∂μ, ∀ᵐ y ∂law μ b x, φ y = L x y := by
  obtain ⟨Z, L, _, hZ, hL, hx⟩ := measurable_fast_lift (f := f.toEquiv) (F := F.toEquiv)
    hl.continuous hm hi hbij
  refine ⟨L, hL, ?_, ?_⟩
  · filter_upwards [hZ, hf.quasiMeasurePreserving.ae hZ] with x hz hz' y hy
    have hy' : f y ∈ FastLeaf f.toEquiv t (f x) := by
      change f.toEquiv y ∈ FastLeaf f.toEquiv t (f.toEquiv x)
      rw [← fast_shift f.toEquiv t x]
      exact mem_image_of_mem _ hy
    have h₁ := (hx x hz).2 y hy
    have h₂ := (hx (f x) hz').2 (f y) hy'
    exact ⟨h₁.1, h₁.2, fast_lift_covariant (f := f.toEquiv) (F := F.toEquiv) hfac he
      (hx (f x) hz').1.injOn h₁ h₂⟩
  · intro B mB hB b G
    have eq := lifting_of_equal_cut hf hi hl hm hid hfac he ht hb hu hbij G
    filter_upwards [hZ, eq] with x hz he'
    filter_upwards [he'] with y hy
    have hp := (hx x hz).1.mapsTo hy
    rw [hid y] at hp
    exact ((fast_lift_eq_iff hid (hx x hz).1.injOn ((hx x hz).2 y hp)).mpr hy).symm

end LedrappierYoung
