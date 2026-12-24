import PesinBridge.SequenceTracks
import PesinBridge.SequenceConjugacy
import PesinBridge.ProjectionBlock

/-!
# Uniform tracking on a positive compact block

For any prescribed positive tracking constant and any positive Borel set,
choose a common smaller tube radius on a compact subset of positive mass.
The normalized trajectories still approach exponentially if the zoom
rate lies strictly below the remaining tube exponent.
-/

open Set Metric Bundle MeasureTheory InvariantGraphs
open scoped ContDiff Manifold
open RenormalisationCLT.Pesin RenormalisationCLT.Pesin.Maldonado

namespace SmoothDynamics.Pesin.GapLinearData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {d du ds : ℕ} {σ a ε : ℝ}
  {C : CollaredTangentAtlas I μ} {J : E ≃L[ℝ] Eu d}
  (D : GapLinearData T.toHomeomorph.toMeasurableEquiv μ
    (C.coordinates.matrixDerivative J T) σ a ε du ds)
  {K δ t R A : ℝ}

local notation "f" => T.toHomeomorph.toEquiv

/-- The extended sequence realizes all actual backward orbits from one
ambient tube. Each point uses half of the prescribed tracking bound. -/
def TrackedAt (z : D.data.reg) (S : GapSequence du ds (a - ε) (σ + ε) K δ)
    (t R A : ℝ) : Prop :=
  ∃ (B : ℝ) (ρ : M → ℝ), 0 < B ∧ Measurable ρ ∧ ∃ L : D.Realizes B ρ z S,
    ∀ y ∈ Tube f t R z, ∀ n : ℕ,
      let p := S.past ((D.chart z).symm y) n
      p ∈ ball 0 (ρ (L.x (-(n : ℤ)))) ∧
        D.chart (L.x (-(n : ℤ))) p = (f).symm^[n] y ∧
        ‖p‖ ≤ A / 2 * Real.exp (-(t - ε) * n)

namespace TrackedAt

variable {D} {z : D.data.reg} {S : GapSequence du ds (a - ε) (σ + ε) K δ}
  (h : D.TrackedAt z S t R A) {y w : M}
include h

theorem mem_target (hy : y ∈ Tube f t R z) : y ∈ (D.chart z).target := by
  obtain ⟨B, ρ, _, _, L, hp⟩ := h
  obtain ⟨hmem, he, _⟩ := hp y hy 0
  have ht := (D.chart _).map_source (L.dom _ (ball_subset_closedBall hmem))
  rw [he] at ht
  simpa only [Nat.cast_zero, neg_zero, Function.iterate_zero_apply, L.center] using ht

theorem tracks (hy : y ∈ Tube f t R z) (hw : w ∈ Tube f t R z) (n : ℕ) :
    S.Tracks (t - ε) A n ((D.chart z).symm y) ((D.chart z).symm w) := by
  obtain ⟨_, _, _, _, _, hp⟩ := h
  intro i _
  refine (norm_sub_le _ _).trans ((add_le_add (hp y hy i).2.2 (hp w hw i).2.2).trans_eq ?_)
  ring

/-- The bound used by the model holonomy theorems, at every backward time. -/
theorem zoom_tracks {θ lam : ℝ} (hθ : 0 ≤ θ) (ha : lam ≤ a - ε - θ) (hb : σ + ε - θ ≤ 0)
    (hy : y ∈ Tube f t R z) (hw : w ∈ Tube f t R z) (i : ℕ) :
    let Z := (S.zoom hθ).charts ha hb
    ‖Z.bwd (0, 0) i ((D.chart z).symm y) - Z.bwd (0, 0) i ((D.chart z).symm w)‖ ≤
      A * Real.exp (-(t - ε - θ) * i) :=
  S.zoom_tracks hθ ha hb (h.tracks hy hw i) i le_rfl

end TrackedAt

/-- Choose the zoom rate above the slow bound, keeping both the fast
expansion and the tracking exponent strictly positive. -/
theorem exists_zoom_rate (h₁ : max 0 (σ + ε) < a - ε)
    (h₂ : max 0 (σ + ε) < t - ε) :
    ∃ θ : ℝ, 0 < θ ∧ σ + ε < θ ∧ 0 < a - ε - θ ∧ 0 < t - ε - θ := by
  obtain ⟨θ, hlo, hhi⟩ := exists_between (lt_min h₁ h₂)
  exact ⟨θ, (le_max_left _ _).trans_lt hlo, (le_max_right _ _).trans_lt hlo,
    sub_pos.mpr (hhi.trans_le (min_le_left _ _)), sub_pos.mpr (hhi.trans_le (min_le_right _ _))⟩

variable [CompactSpace M] [IsFiniteMeasure μ]

omit [I.Boundaryless] in
/-- Extract a compact set of positive mass without requiring the map
from regular centers to frames or to cutoff extensions to be measurable. -/
private theorem exists_common_radius {ρ : M → ℝ} (hm : Measurable ρ)
    (hr : ∀ x, 0 < ρ x) {B : ℝ} (hB : 0 < B) (hA : 0 < A)
    (U : Set M) (hU : MeasurableSet U) (hp : 0 < μ U) :
    ∃ R > (0 : ℝ), ∃ V ⊆ U, IsCompact V ∧ 0 < μ V ∧ V ⊆ D.data.reg ∧
      ∀ x ∈ V, B * D.data.K x * R < min (ρ x) (A / 2) := by
  let W (r : {r : ℚ // 0 < (r : ℝ)}) :=
    (U ∩ D.data.reg) ∩ {x | B * D.data.K x * r.val < min (ρ x) (A / 2)}
  have hcov : U ∩ D.data.reg ⊆ ⋃ r, W r := by
    intro x hx
    have hK : 0 < B * D.data.K x := mul_pos hB (zero_lt_one.trans_le (D.data.one_le_K _))
    obtain ⟨r, hr₀, hlt⟩ := exists_rat_btwn (div_pos (lt_min (hr x) (half_pos hA)) hK)
    refine mem_iUnion.mpr ⟨⟨r, hr₀⟩, hx, ?_⟩
    exact (mul_comm _ _).trans_lt ((lt_div_iff₀ hK).mp hlt)
  have hp' : 0 < μ (U ∩ D.data.reg) := by
    rw [← compl_compl D.data.reg, ← sdiff_eq, measure_sdiff_null D.data.measure_reg_compl]
    exact hp
  have hsome : ∃ r, 0 < μ (W r) := by
    by_contra! hn
    exact (hp'.trans_le (measure_mono hcov)).ne'
      (measure_iUnion_null fun i => nonpos_iff_eq_zero.mp (hn i))
  obtain ⟨r, hs⟩ := hsome
  have hmeas : MeasurableSet (W r) :=
    (hU.inter D.data.measurableSet_reg).inter
      (measurableSet_lt ((measurable_const.mul D.data.measurable_K).mul measurable_const)
        (hm.min measurable_const))
  obtain ⟨V, hV, hc, hpos⟩ := hmeas.exists_lt_isCompact hs
  exact ⟨r.val, r.property, V, fun x hx => (hV hx).1.1, hc, hpos,
    fun x hx => (hV hx).1.2, fun x hx => (hV hx).2⟩

variable [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Every positive measurable set contains a positive compact block
supporting a uniform tracking estimate at an arbitrarily small error
tolerance. Both the tube radius and the tracking constant are uniform. -/
theorem exists_tracking_block {β : ℝ} (hT : IsC1PlusHolder I I β T)
    (hβ : 0 < β) (hβ' : β ≤ 1) (ht : ε / (β / 2) + ε ≤ t) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ δ > 0, ∀ A > (0 : ℝ), ∀ U : Set M, MeasurableSet U → 0 < μ U →
      ∃ R > (0 : ℝ), ∃ V ⊆ U, IsCompact V ∧ 0 < μ V ∧ V ⊆ D.data.reg ∧
        ∀ z : D.data.reg, (z : M) ∈ V → ∃ S : GapSequence du ds (a - ε) (σ + ε) K δ,
          S.β = β / 2 ∧ D.TrackedAt z S t R A := by
  by_cases h : Nonempty M
  · obtain ⟨K, hK, hseq⟩ := D.exists_gap_sequences hT hβ hβ'
    refine ⟨K, hK, fun δ hδ A hA U hU hp => ?_⟩
    obtain ⟨B, hB, ρ, hm, hr, hr', hS⟩ := hseq δ hδ
    obtain ⟨R, hR, V, hVU, hc, hv, hreg, hbound⟩ :=
      D.exists_common_radius hm (fun x => (hr x).1) hB hA U hU hp
    refine ⟨R, hR, V, hVU, hc, hv, hreg, fun z hz => ?_⟩
    obtain ⟨S, hβS, ⟨L⟩⟩ := hS z
    obtain ⟨hsmall, hab⟩ := lt_min_iff.mp (hbound z hz)
    refine ⟨S, hβS, B, ρ, hB, hm, L, fun y hy n => ?_⟩
    obtain ⟨hmem, he, hd⟩ :=
      L.past_of_tube hB (fun x => (hr' x).2) ht hsmall hy n
    exact ⟨hmem, he, hd.trans (mul_le_mul_of_nonneg_right hab.le (Real.exp_pos _).le)⟩
  · refine ⟨1, le_rfl, fun _ _ _ _ U _ hp => ?_⟩
    obtain ⟨x, _⟩ := nonempty_of_measure_ne_zero hp.ne'
    exact (h ⟨x⟩).elim

end SmoothDynamics.Pesin.GapLinearData
