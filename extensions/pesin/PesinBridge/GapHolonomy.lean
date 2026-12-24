import PesinBridge.AffinePatch
import PesinBridge.SequenceConjugacy
import PesinBridge.SequenceSmall
import PesinBridge.CompactImageBound

/-!
# Quantitative absolute continuity for a nonautonomous spectral gap

Exponential rescaling in the past places the slow block below zero.
A compact target need only admit matching points on the source slice.
No measurable holonomy, a priori Jacobian estimate or transverse
regularity of the matching is assumed.
-/

open Set Metric Filter MeasureTheory
open scoped ContDiff NNReal
open RenormalisationCLT.Pesin.Maldonado

noncomputable section

namespace SmoothDynamics.Pesin

variable {du ds : ℕ} {a b K δ σ : ℝ}

open MeasureTheory.Measure Topology

variable {t D β J : ℝ}

/-- A uniform supply of smooth comparisons at finite depths. The
sequence and slices may be chosen after the accuracy and the depth. -/
def UniformPatches (du ds : ℕ) (a b K δ β t D J : ℝ) : Prop :=
  ∀ r > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ S : GapSequence du ds a b K δ,
    S.β = β → ∀ (A : Coord du ds →L[ℝ] Coord du ds) (v p q : Coord du ds),
    ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ 1 / 4 →
    PatchEstimate A v p q (S.Tracks t D n) (r / 2) J

set_option maxHeartbeats 1400000 in
/-- Choose the perturbation size before constructing any of the chart
systems. In particular b may be positive. -/
theorem exists_uniform_patches (du ds : ℕ) (hK : 1 ≤ K)
    (ha : max 0 b < a) (ht : max 0 b < t) :
    ∃ d > (0 : ℝ), ∀ δ ∈ Ioo 0 d, ∀ β > (0 : ℝ), ∀ D ≥ (0 : ℝ),
      ∃ J > (0 : ℝ), UniformPatches du ds a b K δ β t D J := by
  obtain ⟨s, hlo, hhi⟩ := exists_between (lt_min ha ht)
  have hs : 0 ≤ s := (le_max_left _ _).trans hlo.le
  have hb : b - s ≤ 0 := sub_nonpos.mpr ((le_max_right _ _).trans hlo.le)
  have hl : 0 < a - s := sub_pos.mpr (lt_min_iff.mp hhi).1
  have hγ : 0 < t - s := sub_pos.mpr (lt_min_iff.mp hhi).2
  obtain ⟨d₀, hd₀, hbase⟩ := exists_uniform_patch (M := ℤ × Coord du ds) hl
  obtain ⟨d, hd, hsmall⟩ := exists_small_chart_error hl hK hγ hs hd₀
  refine ⟨d, hd, ?_⟩
  intro δ hδ β hβ D hD
  obtain ⟨he, hm, hg, hsl⟩ := hsmall δ hδ
  obtain ⟨J, hJ, hmodel⟩ := hbase _ he _ β _ D du ds hm hβ hg hD hsl
  refine ⟨J, hJ, ?_⟩
  intro r hr
  filter_upwards [(tendsto_patch_error he.1 hg D).eventually_lt_const (half_pos hr)]
    with n hn S hS A v p q hA
  let Z := S.zoom hs
  have hα : Z.β = β := by simpa [Z] using hS
  have h := hmodel Z.shift _ (Z.charts le_rfl hb) rfl hα _ (Z.charts_reg le_rfl hb 0)
    A v p q hA n
  obtain ⟨e, hc, hi, hbound⟩ := h
  refine ⟨e, hc, hi, ?_⟩
  intro y z hy hz hyz
  have h' := hbound y z hy hz (S.zoom_tracks hs le_rfl hb hyz)
  obtain ⟨x, hx, hread, hclose⟩ := h'.2.2
  exact ⟨h'.1.trans hn.le, h'.2.1, x, hx, hread, (S.zoom_tracks_iff hs le_rfl hb).mpr hclose⟩

/-- A packet of paired transverse parameters through depth n.
No choice of a function between the two sets is needed. -/
def PairedPacket (du ds : ℕ) (a b K δ β t D : ℝ) (n : ℕ)
    (U V : Set (Eu ds)) : Prop :=
  ∃ (S : GapSequence du ds a b K δ) (A : Coord du ds →L[ℝ] Coord du ds)
    (v p q : Coord du ds), S.β = β ∧
    ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ 1 / 4 ∧
    ∀ c ∈ V, ∃ y z, (A y + v).1 = (A p + v).1 ∧ (A z + v).1 = (A q + v).1 ∧
      (A y + v).2 ∈ U ∧ (A z + v).2 = c ∧ S.Tracks t D n y z

/-- The inverse image of the target is close to the source, with a
uniform bound for the forward Jacobian there. -/
theorem UniformPatches.pullback (h : UniformPatches du ds a b K δ β t D J)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ U V : Set (Eu ds), PairedPacket du ds a b K δ β t D n U V →
      ∃ e : Eu ds ≃ₜ Eu ds, ContDiff ℝ 1 e ∧ e.symm '' V ⊆ thickening r U ∧
        ∀ x ∈ e.symm '' V, |LinearMap.det (fderiv ℝ e x : Eu ds →ₗ[ℝ] Eu ds)| ≤ J := by
  filter_upwards [h r hr] with n hn U V hp
  obtain ⟨S, A, v, p, q, hS, hA, hpair⟩ := hp
  obtain ⟨e, hc, _, hbound⟩ := hn S hS A v p q hA
  refine ⟨e, hc, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨y, z, hy, hz, hU, rfl, ht⟩ := hpair c hc
    exact mem_thickening_iff.mpr ⟨_, hU, (hbound y z hy hz ht).1.trans_lt (half_lt_self hr)⟩
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨y, z, hy, hz, _, rfl, ht⟩ := hpair c hc
    exact (hbound y z hy hz ht).2.1

/-- Quantitative transverse comparison. The sequence, affine coordinates
and matching pairs may even change along an unbounded set of depths. -/
theorem UniformPatches.volume (h : UniformPatches du ds a b K δ β t D J)
    (κ : Measure (Eu ds)) [IsAddHaarMeasure κ] {U V : Set (Eu ds)}
    (hu : IsCompact U) (hv : IsCompact V)
    (hp : ∃ᶠ n : ℕ in atTop, PairedPacket du ds a b K δ β t D n U V) :
    κ V ≤ ENNReal.ofReal J * κ U := by
  apply InvariantGraphs.measure_le_of_compact_approx κ hu hv
  intro r hr
  obtain ⟨_, hn, hh⟩ := (hp.and_eventually (h.pullback hr)).exists
  exact hh U V hn

end SmoothDynamics.Pesin
