import TheoremBBridge.SpectrumVolumeChart

/-!
# Continuous invariant tangent lines

Local generators suffice for continuity of the one-step expansion.
They need neither consistent signs nor a fixed length. Birkhoff then
gives the Lyapunov rate of every nonzero vector in the line at once.
-/

open MeasureTheory Filter Manifold Bundle Set ErgodicTheory
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology ContDiff

namespace LedrappierYoung

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

/-- A real invariant line with continuous local generators. -/
structure InvariantTangentLine (d : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace E(d) M]
    [IsManifold I(d) 1 M] (f : M → M)
    (L : ∀ x : M, Submodule ℝ (TangentSpace I(d) x)) : Prop where
  local_span : ∀ x, ∃ v : ∀ y : M, TangentSpace I(d) y,
    ContinuousAt (fun y => (⟨y, v y⟩ : TangentBundle I(d) M)) x ∧
    ∀ᶠ y in 𝓝 x, v y ≠ 0 ∧ L y = ℝ ∙ v y
  invariant : ∀ x, ∀ v ∈ L x, mfderiv I(d) I(d) f x v ∈ L (f x)

/-- The intrinsic length expansion in the chosen line. -/
noncomputable def lineExpansion (d : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace E(d) M]
    [RiemannianBundle TX(d,M)] (f : M → M) (L : ∀ x : M, Submodule ℝ (TangentSpace I(d) x))
    (x : M) : ℝ := ‖(mfderiv I(d) I(d) f x).comp (L x).subtypeL‖

/-- The average logarithmic length expansion. -/
noncomputable def lineExponent (d : ℕ) {M : Type} [TopologicalSpace M] [MeasurableSpace M]
    [ChartedSpace E(d) M] [RiemannianBundle TX(d,M)] (μ : Measure M)
    (f : M → M) (L : ∀ x : M, Submodule ℝ (TangentSpace I(d) x)) : ℝ :=
  ∫ x, Real.log (lineExpansion d f L x) ∂μ

private theorem norm_line {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V →L[ℝ] W) {P : Submodule ℝ V}
    {u : V} (hu : u ≠ 0) (hp : P = ℝ ∙ u) :
    ‖A.comp P.subtypeL‖ = ‖A u‖ / ‖u‖ ∧
      ∀ v ∈ P, ‖A v‖ = ‖A.comp P.subtypeL‖ * ‖v‖ := by
  have he (v : V) (hv : v ∈ P) : ‖A v‖ = ‖A u‖ / ‖u‖ * ‖v‖ := by
    rw [hp] at hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, norm_smul, norm_smul, mul_left_comm, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]
  have hn : ‖A.comp P.subtypeL‖ = ‖A u‖ / ‖u‖ := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      (fun v => (he v v.property).le)) ?_
    apply (div_le_iff₀ (norm_pos_iff.mpr hu)).mpr
    exact (A.comp P.subtypeL).le_opNorm ⟨u, hp.symm ▸ Submodule.mem_span_singleton_self u⟩
  exact ⟨hn, fun v hv => by rw [hn]; exact he v hv⟩

namespace InvariantTangentLine

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace E(d) M]
    [IsManifold I(d) 1 M] {f : M → M} {L : ∀ x : M, Submodule ℝ (TangentSpace I(d) x)}

/-- In the orientable case one may start from a single nonvanishing section. -/
theorem of_section {v : ∀ x : M, TangentSpace I(d) x}
    (hv : Continuous (fun x => (⟨x, v x⟩ : TangentBundle I(d) M))) (hn : ∀ x, v x ≠ 0)
    (hi : ∀ x, ∃ a : ℝ, mfderiv I(d) I(d) f x (v x) = a • v (f x)) :
    InvariantTangentLine d f (fun x => ℝ ∙ v x) := by
  refine ⟨fun x => ⟨v, hv.continuousAt, .of_forall fun y => ⟨hn y, rfl⟩⟩, ?_⟩
  intro x w hw
  obtain ⟨a, ha⟩ := hi x
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [map_smul, ha, smul_smul]
  exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩

theorem nontrivial (h : InvariantTangentLine d f L) (x : M) :
    ∃ v ∈ L x, v ≠ 0 := by
  obtain ⟨v, _, hv⟩ := h.local_span x
  obtain ⟨hn, hs⟩ := hv.self_of_nhds
  rw [hs]
  exact ⟨_, Submodule.mem_span_singleton_self _, hn⟩

variable [RiemannianBundle TX(d,M)]

theorem norm_eq (h : InvariantTangentLine d f L) (x : M) {v : TangentSpace I(d) x}
    (hv : v ∈ L x) : ‖mfderiv I(d) I(d) f x v‖ = lineExpansion d f L x * ‖v‖ := by
  obtain ⟨w, _, hw⟩ := h.local_span x
  obtain ⟨hn, hs⟩ := hw.self_of_nhds
  exact (norm_line _ hn hs).2 v hv

variable {T : M ≃ M}

omit [IsManifold I(d) 1 M] [RiemannianBundle TX(d,M)] in
theorem left_derivative (hf : ContMDiff I(d) I(d) 1 T)
    (hi : ContMDiff I(d) I(d) 1 T.symm) (x : M) (v : TangentSpace I(d) x) :
    mfderiv I(d) I(d) T.symm (T x) (mfderiv I(d) I(d) T x v) = v := by
  have hc := mfderiv_comp x (hi.mdifferentiable one_ne_zero (T x))
    (hf.mdifferentiable one_ne_zero x)
  rw [show ⇑T.symm ∘ ⇑T = id from funext T.symm_apply_apply, mfderiv_id] at hc
  exact (DFunLike.congr_fun hc v).symm

theorem expansion_pos (h : InvariantTangentLine d T L)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm) (x : M) :
    0 < lineExpansion d T L x := by
  obtain ⟨v, hv, hn⟩ := h.nontrivial x
  have hinv := left_derivative hf hi x v
  have hne : mfderiv I(d) I(d) T x v ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hinv
    exact hn hinv.symm
  exact pos_of_mul_pos_left ((norm_pos_iff.mpr hne).trans_eq (h.norm_eq _ hv)) (norm_nonneg _)

omit [RiemannianBundle TX(d,M)] in
theorem iterate_mem (h : InvariantTangentLine d f L) (hf : ContMDiff I(d) I(d) 1 f)
    {x : M} {v : TangentSpace I(d) x} (hv : v ∈ L x) (n : ℕ) :
    mfderiv I(d) I(d) (f^[n]) x v ∈ L (f^[n] x) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero, mfderiv_id]
    exact hv
  | succ n ih =>
    rw [Function.iterate_succ', mfderiv_comp x (hf.mdifferentiable one_ne_zero _)
      ((hf.iterate n).mdifferentiable one_ne_zero _)]
    exact h.invariant _ _ ih

theorem iterate_norm (h : InvariantTangentLine d T L)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    {x : M} {v : TangentSpace I(d) x} (hv : v ∈ L x) (n : ℕ) :
    tangentNorm d T x v n =
      Real.exp (birkhoffSum T (fun y => Real.log (lineExpansion d T L y)) n x) * ‖v‖ := by
  unfold tangentNorm
  induction n with
  | zero => simp [mfderiv_id]; rfl
  | succ n ih =>
    rw [Function.iterate_succ', mfderiv_comp x (hf.mdifferentiable one_ne_zero _)
      ((hf.iterate n).mdifferentiable one_ne_zero _), ContinuousLinearMap.comp_apply,
      h.norm_eq _ (h.iterate_mem hf hv n), ih, birkhoffSum_succ, Pi.add_apply,
      Function.comp_apply, Real.exp_add, Real.exp_log (h.expansion_pos hf hi _)]
    ring

variable [IsContinuousRiemannianBundle E(d) TX(d,M)]

private theorem norm_cont {b : M → M} {v : ∀ x, TangentSpace I(d) (b x)} {x : M}
    (hv : ContinuousAt (fun y => (⟨b y, v y⟩ : TangentBundle I(d) M)) x) :
    ContinuousAt (fun y => ‖v y‖) x := by
  have he := ContinuousAt.inner_bundle (F := E(d)) (E := TX(d,M)) (b := b)
    (v := v) (w := v) hv hv
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using he.sqrt

/-- Continuity in local generators is enough for integrability on the compact base. -/
theorem continuous_expansion (h : InvariantTangentLine d f L) (hf : ContMDiff I(d) I(d) 1 f) :
    Continuous (lineExpansion d f L) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨v, hv, hs⟩ := h.local_span x
  have h₁ := norm_cont (b := id) (v := v) hv
  have h₂ := norm_cont (b := f) (v := fun y => mfderiv I(d) I(d) f y (v y))
    ((hf.continuous_tangentMap le_rfl).continuousAt.comp hv)
  apply (h₂.div h₁ (norm_ne_zero_iff.mpr hs.self_of_nhds.1)).congr_of_eventuallyEq
  filter_upwards [hs] with y hy
  exact (norm_line (mfderiv I(d) I(d) f y) hy.1 hy.2).1

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ]

/-- Birkhoff applies to every vector in the line on a single full set. -/
theorem ae_rate (h : InvariantTangentLine d T L) (he : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm) :
    ∀ᵐ x ∂μ, ∀ v ∈ L x, v ≠ 0 → HasRate (tangentNorm d T x v) (lineExponent d μ T L) := by
  have hlog : Continuous (fun y => Real.log (lineExpansion d T L y)) :=
    (h.continuous_expansion hf).log (fun y => (h.expansion_pos hf hi y).ne')
  have hb := tendsto_birkhoffAverage_ae_integral he
    (hlog.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  filter_upwards [hb] with x hx v hv hn
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hn
  refine ⟨.of_forall fun n => ?_, ?_⟩
  · rw [h.iterate_norm hf hi hv n]
    exact mul_pos (Real.exp_pos _) hp
  · have ht := hx.add (hasRate_const hp).2
    rw [add_zero] at ht
    refine ht.congr' (.of_forall fun n => ?_)
    dsimp only
    rw [h.iterate_norm hf hi hv n, Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp,
      mul_add, birkhoffAverage, smul_eq_mul]

end InvariantTangentLine

end LedrappierYoung
