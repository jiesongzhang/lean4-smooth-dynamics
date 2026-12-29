import PesinBridge.GapPartner
import PesinBridge.HolonomyLimit

/-!
# Absolute continuity of fast holonomy for nonautonomous gap sequences

Let the derivative blocks at the origins have bounds exp(a) from below
and exp(b) from above. For sufficiently small C¹ perturbations with
Hölder derivative, the full-past tracking relation at a rate t between
max(0,b) and a defines a homeomorphism between any two parallel
coordinate sections. Both directions have uniformly bounded volume
distortion at bounded horizontal separation. The slow exponent b may
be positive.
-/

open Set Metric Filter MeasureTheory
open scoped ContDiff NNReal
open RenormalisationCLT.Pesin.Maldonado

noncomputable section

namespace SmoothDynamics.Pesin

variable {du ds : ℕ} {a b K δ σ : ℝ}

open MeasureTheory.Measure

namespace GapSequence

/-- Points that approach one another with a common exponential bound
throughout the past. -/
def Related (S : GapSequence du ds a b K δ) (t : ℝ) (p q : Coord du ds) : Prop :=
  ∃ D ≥ (0 : ℝ), ∀ n : ℕ, S.Tracks t D n p q

theorem Related.symm {S : GapSequence du ds a b K δ} {t : ℝ} {p q : Coord du ds}
    (h : S.Related t p q) : S.Related t q p := by
  obtain ⟨D, hd, hh⟩ := h
  exact ⟨D, hd, fun n => (hh n).symm⟩

theorem Related.trans {S : GapSequence du ds a b K δ} {t : ℝ} {p q r : Coord du ds}
    (h : S.Related t p q) (h' : S.Related t q r) : S.Related t p r := by
  obtain ⟨D, hd, hh⟩ := h
  obtain ⟨L, hl, hk⟩ := h'
  refine ⟨D + L, add_nonneg hd hl, ?_⟩
  intro n i hi
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (S.past q i) _).trans
    (add_le_add (hh n i hi) (hk n i hi))

/-- The graph is determined by the dynamics. The same comparison
constant works for all subsets, with no measurability restriction. -/
structure IsFastHolonomy (S : GapSequence du ds a b K δ) (t J : ℝ)
    (u v : Eu du) (H : Eu ds ≃ₜ Eu ds) : Prop where
  graph : ∀ x y, H x = y ↔ S.Related t (u,x) (v,y)
  rate : ∀ x n, S.Tracks t ‖u-v‖ n (u,x) (v,H x)
  forward : ∀ (κ : Measure (Eu ds)) [IsAddHaarMeasure κ] (U : Set (Eu ds)),
    κ (H '' U) ≤ ENNReal.ofReal J * κ U
  backward : ∀ (κ : Measure (Eu ds)) [IsAddHaarMeasure κ] (V : Set (Eu ds)),
    κ (H.symm '' V) ≤ ENNReal.ofReal J * κ V

variable {t J : ℝ} {u v : Eu du} {S : GapSequence du ds a b K δ}
  {H : Eu ds ≃ₜ Eu ds}

/-- Mutual absolute continuity of the induced transverse measures. -/
theorem IsFastHolonomy.measureClass (h : S.IsFastHolonomy t J u v H)
    (κ : Measure (Eu ds)) [IsAddHaarMeasure κ] : κ.map H ≪ κ ∧ κ ≪ κ.map H := by
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun V hV hz => ?_
    rw [Measure.map_apply H.continuous.measurable hV]
    rw [show H ⁻¹' V = H.symm '' V from (H.symm.image_eq_preimage_symm V).symm]
    exact nonpos_iff_eq_zero.mp ((h.backward κ V).trans_eq (by rw [hz, mul_zero]))
  · refine Measure.AbsolutelyContinuous.mk fun V hV hz => ?_
    rw [Measure.map_apply H.continuous.measurable hV] at hz
    have he := h.forward κ (H ⁻¹' V)
    rw [image_preimage_eq V H.surjective, hz, mul_zero] at he
    exact nonpos_iff_eq_zero.mp he

theorem IsFastHolonomy.comp {w : Eu du} {J' J'' : ℝ} {G L : Eu ds ≃ₜ Eu ds}
    (h : S.IsFastHolonomy t J u v H) (hg : S.IsFastHolonomy t J' v w G)
    (hl : S.IsFastHolonomy t J'' u w L) : H.trans G = L := by
  ext x : 1
  exact ((hl.graph _ _).mpr (((h.graph _ _).mp rfl).trans ((hg.graph _ _).mp rfl))).symm

end GapSequence

set_option maxHeartbeats 1400000 in
/-- Two-sided absolute continuity in the global chart model. The
smallness threshold is independent of the sequence, the two sections
and their distance. -/
theorem absolute_continuity_gap_holonomy (du ds : ℕ) {t : ℝ} (hK : 1 ≤ K)
    (hb : max 0 b < t) (ha : t < a) :
    ∃ d > (0 : ℝ), ∀ δ ∈ Ioo 0 d, ∀ β > (0 : ℝ), ∀ R ≥ (0 : ℝ),
      ∃ J > (0 : ℝ), ∀ S : GapSequence du ds a b K δ, S.β = β →
        ∀ u v : Eu du, ‖u - v‖ ≤ R →
        ∃! H : Eu ds ≃ₜ Eu ds, S.IsFastHolonomy t J u v H := by
  obtain ⟨d₁, hd₁, hm⟩ := exists_gap_partner_scale du ds hK hb ha
  obtain ⟨d₂, hd₂, hp⟩ := exists_uniform_patches du ds hK (hb.trans ha) hb
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
  intro δ hδ β hβ R hR
  have hs := hp δ ⟨hδ.1, (lt_min_iff.mp hδ.2).2⟩ β hβ
  obtain ⟨J, hJ, hpatch⟩ := hs R hR
  refine ⟨J, hJ, ?_⟩
  intro S hS u v huv
  subst β
  have hm' := hm δ ⟨hδ.1, (lt_min_iff.mp hδ.2).1⟩ S
  choose f hf using fun x : Eu ds => hm' (u,x) v
  choose g hg using fun y : Eu ds => hm' (v,y) u
  have hf' (x : Eu ds) (n : ℕ) : S.Tracks t R n (u,x) (v,f x) := (hf x n).mono huv
  have hg' (y : Eu ds) (n : ℕ) : S.Tracks t R n (v,y) (u,g y) :=
    (hg y n).mono ((norm_sub_rev v u).trans_le huv)
  have hl : Function.LeftInverse g f := fun x =>
    GapSequence.partner_unique hs (hg (f x)) (fun n => (hf x n).symm)
  have hr : Function.RightInverse g f := fun y =>
    GapSequence.partner_unique hs (hf (g y)) (fun n => (hg y n).symm)
  let H : Eu ds ≃ₜ Eu ds :=
    ⟨⟨f, g, hl, hr⟩, GapSequence.continuous_partner hpatch hf',
      GapSequence.continuous_partner hpatch hg'⟩
  refine ⟨H, ⟨?_, hf, ?_, ?_⟩, ?_⟩
  · intro x y
    constructor
    · rintro rfl
      exact ⟨_, hR, hf' x⟩
    · rintro ⟨_, _, hxy⟩
      exact GapSequence.partner_unique hs (hf x) hxy
  · exact fun κ _ U => GapSequence.volume_partner (f := H) hpatch hf' κ U
  · exact fun κ _ V => GapSequence.volume_partner (f := H.symm) hpatch hg' κ V
  intro G hG
  ext x : 1
  exact GapSequence.partner_unique hs (hG.rate x) (hf x)

end SmoothDynamics.Pesin
