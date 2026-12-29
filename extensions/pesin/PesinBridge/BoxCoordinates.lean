import PesinBridge.FastBoxConstruction
import PesinBridge.FastBox

/-!
# Transverse coordinates from the reference slice of a plaque box
-/

open Set Filter MeasureTheory Metric
open scoped NNReal MeasureTheory
namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)

variable {X : Type} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {f : X ≃ X} {t : ℝ} {k du : ℕ}

namespace FastBox

variable (b : FastBox μ f t k du) {x y : X} {s u : E(du)}

/-- The transverse label of a center, measured at a reference level s. -/
def label (s : E(du)) (x : X) := b.ρ (b.q (x,s))

theorem lip_π : ∃ L : ℝ≥0, LipschitzOnWith L b.π b.D := by
  obtain ⟨L, hL⟩ := b.lip
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have h := hL.dist_le_mul x hx y hy
  rw [Prod.dist_eq] at h
  exact (le_max_left _ _).trans h

theorem cont_π : ContinuousOn b.π b.A :=
  b.lip_π.choose_spec.continuousOn.mono b.sub

theorem cont_ρ_D : ContinuousOn b.ρ b.D := b.lip.choose_spec.continuousOn.snd

theorem cont_ρ : ContinuousOn b.ρ b.A := b.cont_ρ_D.mono b.sub

theorem window_pos : 0 < (μH[Module.finrank ℝ E(du)] : Measure E(du)) b.B := by
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero b.pos.ne'
  exact (isOpen_interior.measure_pos _ ⟨b.π x, b.window x hx⟩).trans_le
    (measure_mono interior_subset)

theorem coord_inj (hx : x ∈ b.D) (hy : y ∈ b.D) (hπ : b.π x = b.π y)
    (hρ : b.ρ x = b.ρ y) : x = y := by
  obtain ⟨J, hJ⟩ := b.lower
  have h := hJ x hx y hy
  rw [hπ, hρ, dist_self, mul_zero] at h
  exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

theorem inj_ρ (u : E(du)) : InjOn b.ρ (b.A ∩ b.π ⁻¹' {u}) := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ he
  exact b.coord_inj (b.sub hx) (b.sub hy) ((show b.π x = u from hx').trans
    (show b.π y = u from hy').symm) he

theorem cont_label (hs : s ∈ b.B) : ContinuousOn (b.label s) b.A := by
  have hc : ContinuousOn (fun x => (x,s)) b.A :=
    (continuous_id.prodMk continuous_const).continuousOn
  exact b.cont_ρ_D.comp (b.cont.comp hc (fun _ hx => ⟨hx, hs⟩))
    (fun z hz => (b.maps z hz s hs).1.1)

theorem partner_eq (hs : s ∈ b.B) (hx : x ∈ b.A) (hy : y ∈ b.A)
    (he : b.label s x = b.label s y) :
    ∀ v ∈ b.B, b.q (x,v) = b.q (y,v) := by
  have h₁ := b.maps x hx s hs
  have h₂ := b.maps y hy s hs
  exact b.coherent x hx y hy s hs
    (b.coord_inj h₁.1.1 h₂.1.1 (h₁.2.trans h₂.2.symm) he)

theorem leaf_of_label_eq (hs : s ∈ b.B) (hx : x ∈ b.A) (hy : y ∈ b.A)
    (he : b.label s x = b.label s y) : y ∈ FastLeaf f t x := by
  have hu := interior_subset (b.window y hy)
  have hl := b.leaf x hx _ hu
  rwa [b.partner_eq hs hx hy he _ hu, b.center y hy] at hl

end FastBox

end InvariantGraphs
