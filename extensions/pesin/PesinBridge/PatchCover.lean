import PesinBridge.GapHolonomy
import PesinBridge.DisjointPatches

/-!
# Comparing transverse volume across different orbit charts

A local packet records the exact pairs in one chart and a region of
the source section containing their finite-time neighbors. Only these
regions must have bounded multiplicity. The actual comparison maps and
their Jacobian bounds are conclusions.
-/

open Set Metric Filter MeasureTheory
open scoped ContDiff NNReal
open RenormalisationCLT.Pesin.Maldonado

noncomputable section

namespace SmoothDynamics.Pesin

variable {du ds : ℕ} {a b K δ σ : ℝ}

open MeasureTheory.Measure Topology InvariantGraphs
open scoped ENNReal Classical

variable {t D β J : ℝ}

/-- The region W can be chosen using only a finite orbit test. It must
contain the source coordinates of the eligible comparison points. -/
def SupportedPacket (du ds : ℕ) (a b K δ β t D : ℝ) (n : ℕ)
    (U V W : Set (Eu ds)) : Prop :=
  ∃ (S : GapSequence du ds a b K δ) (A : Coord du ds →L[ℝ] Coord du ds)
    (v p q : Coord du ds), S.β = β ∧
    ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ 1 / 4 ∧
    ∀ c ∈ V, ∃ y z, (A y + v).1 = (A p + v).1 ∧ (A z + v).1 = (A q + v).1 ∧
      (A y + v).2 ∈ U ∧ (A z + v).2 = c ∧ S.Tracks t D n y z ∧
      ∀ y', (A y' + v).1 = (A p + v).1 → S.Tracks t D n y' y → (A y' + v).2 ∈ W

theorem UniformPatches.supported (h : UniformPatches du ds a b K δ β t D J)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ U V W : Set (Eu ds),
      SupportedPacket du ds a b K δ β t D n U V W →
      ∃ e : Eu ds ≃ₜ Eu ds, ContDiff ℝ 1 e ∧ e.symm '' V ⊆ thickening r U ∧
        (∀ x ∈ e.symm '' V, |LinearMap.det (fderiv ℝ e x : Eu ds →ₗ[ℝ] Eu ds)| ≤ J) ∧
        e.symm '' V ⊆ W := by
  filter_upwards [h r hr] with n hn U V W hp
  obtain ⟨S, A, v, p, q, hS, hA, hpair⟩ := hp
  obtain ⟨e, hc, _, hbound⟩ := hn S hS A v p q hA
  refine ⟨e, hc, ?_, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨y, z, hy, hz, hU, rfl, ht, _⟩ := hpair c hc
    exact mem_thickening_iff.mpr ⟨_, hU, (hbound y z hy hz ht).1.trans_lt (half_lt_self hr)⟩
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨y, z, hy, hz, _, rfl, ht, _⟩ := hpair c hc
    exact (hbound y z hy hz ht).2.1
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨y, z, hy, hz, _, rfl, ht, hw⟩ := hpair c hc
    obtain ⟨y', h₁, h₂, h₃⟩ := (hbound y z hy hz ht).2.2
    exact h₂ ▸ hw y' h₁ h₃

/-- A finite collection with a prescribed total target mass. -/
def PacketCover (du ds : ℕ) (a b K δ β t D : ℝ) (κ : Measure (Eu ds))
    (U : Set (Eu ds)) (m n : ℕ) (c : ℝ≥0∞) : Prop :=
  ∃ (N : ℕ) (V W : Fin N → Set (Eu ds)), (∀ i, IsCompact (V i)) ∧
    c ≤ ∑ i, κ (V i) ∧
    (∀ i, SupportedPacket du ds a b K δ β t D n U (V i) (W i)) ∧
    ∀ᵐ x ∂κ, {i ∈ (Finset.univ : Finset (Fin N)) | x ∈ W i}.card ≤ m

/-- One comparison constant applies even if every packet and every
depth use different chart sequences. -/
theorem UniformPatches.volume_of_covers (h : UniformPatches du ds a b K δ β t D J)
    (κ : Measure (Eu ds)) [IsAddHaarMeasure κ] {U : Set (Eu ds)} (hu : IsCompact U)
    {m : ℕ} {c : ℝ≥0∞}
    (hp : ∃ᶠ n : ℕ in atTop, PacketCover du ds a b K δ β t D κ U m n c) :
    c ≤ ENNReal.ofReal J * (m : ℝ≥0∞) * κ U := by
  refine mass_le_of_ae_bounded_patches κ hu m ?_
  intro r hr
  obtain ⟨n, ⟨N, V, W, hV, hmass, hpair, hover⟩, hn⟩ :=
    (hp.and_eventually (h.supported hr)).exists
  choose e he hs hd hw using fun i => hn _ _ _ (hpair i)
  refine ⟨N, V, e, hV, hmass, he, hs, hd, ?_⟩
  filter_upwards [hover] with x hx
  refine (Finset.card_le_card ?_).trans hx
  intro i hi
  obtain ⟨hmem, hi⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hmem, hw i hi⟩

end SmoothDynamics.Pesin
