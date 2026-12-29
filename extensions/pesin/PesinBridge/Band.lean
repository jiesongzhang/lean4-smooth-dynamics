import PesinBridge.Spectrum

/-!
# Tangent fast bands from strict backward decay

The backward ultrametric growth filtration works simultaneously at all
thresholds. A gap lets us replace a strict test by the closed band at its
upper endpoint. This does not require the observation to be differentiable.
-/

open Filter MeasureTheory ErgodicTheory Module Bundle Manifold Set
open scoped Topology Manifold
open SmoothDynamics.MatrixFlags SmoothDynamics.Frame SmoothDynamics.QuotientFlags
open SmoothDynamics.GrowthTransport

namespace SmoothDynamics.Pesin

/-- An orbit of growth rate s decays strictly faster than the threshold
exactly when s is strictly smaller than its negative. -/
theorem decay_iff {q : ℕ → ℝ} {s τ : ℝ} (h : HasRate q s) :
    (∃ r : ℝ, τ < r ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      q n ≤ B * Real.exp (-r * n)) ↔ s < -τ := by
  constructor
  · rintro ⟨r, hr, B, hB, hq⟩
    have hex : HasRate (fun n : ℕ => Real.exp (-r * n)) (-r) := by
      refine ⟨.of_forall fun _ => Real.exp_pos _, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Real.log_exp, ← div_eq_inv_mul, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne']
    refine lt_of_le_of_lt (h.le_of_bounded hex (show 0 < B + 1 by linarith) ?_) (neg_lt_neg hr)
    filter_upwards [hq] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · intro hs
    obtain ⟨r, hr, hr'⟩ := exists_between hs
    refine ⟨-r, by linarith, 1, zero_le_one, ?_⟩
    filter_upwards [h.1, h.2.eventually_lt_const hr, eventually_gt_atTop 0] with n hn hq hpos
    rw [one_mul, neg_neg, ← Real.log_le_iff_le_exp hn]
    rw [← div_eq_inv_mul] at hq
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr hpos)).mp hq).le

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : X ≃ᵐ X} {d : ℕ} {N : Type} [TopologicalSpace N] [MeasurableSpace N]
  [ChartedSpace E(d) N] [IsManifold I(d) 1 N] [RiemannianBundle R(d,N)]
  [T2Space N] [CompactSpace N] [BorelSpace N] {φ : X → N} {F : N ≃ N}

set_option maxHeartbeats 600000 in
/-- Identify the tangent band along a measurable observation on a single
full-measure set, independently of the choice of gap and splitting. -/
theorem ae_fast_band (u : Choice d N) (hT : Ergodic T μ)
    (hF : ContMDiff I(d) I(d) 1 F) (hi : ContMDiff I(d) I(d) 1 F.symm)
    (hm : Measurable φ) (hφ : Function.Semiconj φ T F) :
    ∀ᵐ x ∂μ, ∀ W, TangentSplitting d F (φ x) W →
      ∀ (m : ℝ → ℕ), (∀ i, finrank ℝ (W i) = m i) →
      ∀ (σ τ a : ℝ), RankGap m σ a → σ < τ → τ < a →
      ∀ v : TangentSpace I(d) (φ x), v ∈ band W (Ici a) ↔
        ∃ r : ℝ, τ < r ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
          tangentNorm d F.symm (φ x) v n ≤ B * Real.exp (-r * n) := by
  obtain ⟨hdet, hmeas, hint, hinv⟩ := gen_spec u F hF hi hm μ
  obtain ⟨hb, hmb, hib, hib'⟩ := backwardData_of hdet hmeas hT.toMeasurePreserving hint hinv
  filter_upwards [ae_forward hT.symm _ hb hmb hib hib',
    isUltrametricGrowth_lambdaBar hT.symm hb hmb hib hib'] with x hx hg
  intro W hW m hdim σ τ a hgap hlo hhi v
  let Q := u.e (φ x)
  let g := lambdaBar (backwardGen (gen u F ∘ φ) T) T.symm x
  have hn {w : TangentSpace I(d) (φ x)} (hw : w ≠ 0) : Q w ≠ 0 :=
    mt Q.map_eq_zero_iff.mp hw
  have hu : IsUltrametricGrowth (g ∘ Q) := by
    constructor
    · intro c w hc
      simp only [Function.comp_apply, map_smul]
      exact hg.scaling c _ hc
    · intro w z hw hz hwz
      have hh := hn hwz
      rw [map_add] at hh
      simp only [Function.comp_apply, map_add]
      exact hg.ultra _ _ (hn hw) (hn hz) hh
  have hr (w : TangentSpace I(d) (φ x)) (hw : w ≠ 0) :
      HasRate (tangentNorm d F.symm (φ x) w) ((g ∘ Q) w) := by
    rw [← backward_rate_iff u hF hi hφ, backward_eq]
    exact hx _ (hn hw)
  have hp (i : ℝ) (w) (hmw : w ∈ W i) (hw : w ≠ 0) : (g ∘ Q) w = -i :=
    tendsto_nhds_unique (hr w hw).2 (((hW.test i w).mp hmw).resolve_left hw).2.2
  have hs (r : ℝ) : hu.sublevel (-r) = band W (Ici r) := by
    have h := slow_eq_band hu (e := fun i => -i) neg_injective hW.total hp (-r)
    simp only [neg_le_neg_iff] at h
    exact h
  by_cases hv : v = 0
  · subst v
    exact iff_of_true (Submodule.zero_mem _)
      ⟨a, hhi, 0, le_rfl, .of_forall (fun n => by simp [tangentNorm])⟩
  rw [decay_iff (hr v hv)]
  constructor
  · intro hv'
    rw [← hs] at hv'
    exact lt_of_le_of_lt (((hu.mem_sublevel _ _).mp hv').resolve_left hv) (neg_lt_neg hhi)
  · intro hv'
    let r := -((g ∘ Q) v)
    have hvr : v ∈ band W (Ici r) := by
      rw [← hs]
      exact (hu.mem_sublevel _ _).mpr (.inr (by simp [r]))
    refine (show band W (Ici r) ≤ band W (Ici a) from ?_) hvr
    refine iSup₂_le fun i hi' => ?_
    by_cases hz : W i = ⊥
    · exact hz.le.trans bot_le
    have hmi : 0 < m i := by
      rw [← hdim, Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
      exact hz
    have hri : r ≤ i := hi'
    have htr : τ < r := by unfold r; linarith only [hv']
    exact le_biSup W (show i ∈ Ici a from hgap.2.2 i ((hlo.trans htr).trans_le hri) hmi)

end SmoothDynamics.Pesin
