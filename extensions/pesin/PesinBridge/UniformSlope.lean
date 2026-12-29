import PesinBridge.ParallelSections

/-!
# Uniform transverse distortion for a pair of parallel sections

The graph transform gives a smallness threshold before any chart dynamics
are specified. This order of quantifiers matters when the dynamics themselves
depend on the cutoff. The argument follows Castro's `UnstableHolonomyProjectedChain`
and uses his graph transform, chain formula and distortion sum directly.
-/

open MeasureTheory Finset
open RenormalisationCLT.Pesin.Maldonado
open RenormalisationCLT.Pesin.Maldonado.ChartBA10

noncomputable section

namespace SmoothDynamics.Pesin

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
    {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
    {C : LyapunovCharts T μ lam δ du ds} {w : M}
    {A : Coord du ds →L[ℝ] Coord du ds} {v p y : Coord du ds}
    {P : ParallelSections C A v}

namespace ParallelSections.Sheet

variable (G : P.Sheet w y)

/-- A single chart step takes a point on the older graph to the next graph. -/
theorem advance (i : ℕ) (b : Eu ds) :
    let u := C.fext (T.symm^[i + 1] w) (G.g (i + 1) b, b)
    u.1 = G.g i u.2 := by
  intro u
  apply (G.eq i u).mpr
  have h := (G.eq (i + 1) (G.g (i + 1) b, b)).mp rfl
  rw [C.fwd_succ_first, show T (T.symm^[i + 1] w) = T.symm^[i] w by
    rw [Function.iterate_succ_apply', T.apply_symm_apply]] at h
  exact h

/-- Tangent slope read on the actual backward orbit. -/
def slopeAt (p : Coord du ds) (i : ℕ) : Eu ds →L[ℝ] Eu du :=
  fderiv ℝ (G.g i) (C.bwd w i p).2

theorem slopeAt_succ (hp : p ∈ P.F.leaf y) (i : ℕ)
    (Γ : Coord du ds → (Eu ds →L[ℝ] Eu du) → Eu ds →L[ℝ] Eu du)
    (hΓ : ∀ z L, ‖L‖ ≤ 1 →
      fderiv ℝ (C.fext (T.symm^[i+1] w)) z ⁻¹' graphCS L = graphCS (Γ z L)) :
    G.slopeAt p (i + 1) = Γ (C.bwd w (i+1) p) (G.slopeAt p i) := by
  have hu : (G.g (i+1) (C.bwd w (i+1) p).2, (C.bwd w (i+1) p).2) =
      C.bwd w (i+1) p := by
    rw [P.level] at hp
    exact Prod.ext (G.anchor _ p hp).symm rfl
  have h := fderiv_eq_inverseGraphTransform (Γ := Γ)
    ((C.contDiff_fext _).differentiable one_ne_zero)
    ((G.smooth i).differentiable one_ne_zero)
    ((G.smooth (i+1)).differentiable one_ne_zero) (G.advance i)
    (C.bwd w (i+1) p).2 (hΓ _ _ (G.slope i _))
  rw [hu, fext_bwd_succ] at h
  exact h

end ParallelSections.Sheet

set_option maxHeartbeats 1000000 in
/-- Smallness depends on the spectral parameter alone for all choices of
dynamics on the model space, including rescaled sequences built later. -/
theorem exists_uniform_log_bound (hl : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), 0 < C.K⁻¹ - δ → ∀ w ∈ C.reg,
      ∀ (A : Coord du ds →L[ℝ] Coord du ds) (v : Coord du ds) (P : ParallelSections C A v)
        (y₁ y₂ : Coord du ds) (G₁ : P.Sheet w y₁) (G₂ : P.Sheet w y₂),
      ∀ p ∈ P.F.leaf y₁, ∀ p' ∈ P.F.leaf y₂, ∀ n : ℕ,
      let z (i : ℕ) := C.bwd w i p
      let z' (i : ℕ) := C.bwd w i p'
      let d := ∑ i ∈ range n, ‖z (i + 1) - z' (i + 1)‖ ^ C.α₂
      let q := Real.exp (-lam + Real.sqrt δ)
      let a := ‖fderiv ℝ (G₁.g 0) p.2 - fderiv ℝ (G₂.g 0) p'.2‖
      |Real.log (|cdet (fderiv ℝ (backwardGraphProjection C w G₁.g n) (z n).2)|) -
        Real.log (|cdet (fderiv ℝ (backwardGraphProjection C w G₂.g n) (z' n).2)|)| ≤
        (ds : ℝ) / (C.K⁻¹ - δ) * (δ * d + δ * ((a + (6 * δ) * d) / (1 - q))) := by
  obtain ⟨r, hr, hgraph⟩ := graph_transform_cs_proof (M := M) lam hl
  refine ⟨min r (lam ^ 2), lt_min hr (sq_pos_of_pos hl), ?_⟩
  intro δ hδ T μ du ds C hm w hw A v P y₁ y₂ G₁ G₂ p hp p' hp' n z z' d q a
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by
    have h := (Real.sqrt_lt' hl).mpr (lt_min_iff.mp hδ.2).2
    linarith)
  rw [(log_abs_cdet_backwardGraphProjection_eq_sum C hw hδ.1.le hm
    G₁.smooth G₁.slope G₁.eq p hp n).2, (log_abs_cdet_backwardGraphProjection_eq_sum C
    hw hδ.1.le hm G₂.smooth G₂.slope G₂.eq p' hp' n).2]
  refine abs_sum_log_csProjected_fderiv_sub_le C hδ.1.le hm (fun i => T.symm^[i+1] w)
    (fun i => z (i+1)) (fun i => z' (i+1)) (G₁.slopeAt p) (G₂.slopeAt p')
    (Real.exp_pos _).le hq n (fun i _ => C.symm_iterate_mem_reg hw (i+1))
    (fun i _ => G₁.slope i _) (fun i _ => G₂.slope i _) ?_
  intro i _
  obtain ⟨Γ, hΓ, hcontraction⟩ := hgraph δ ⟨hδ.1, (lt_min_iff.mp hδ.2).1⟩ T μ du ds C
    _ (C.symm_iterate_mem_reg hw (i+1))
  have hpre := fun z L hL => (hΓ z L hL).1
  rw [G₁.slopeAt_succ hp i Γ hpre, G₂.slopeAt_succ hp' i Γ hpre]
  exact hcontraction _ _ _ _ (G₁.slope i _) (G₂.slope i _)

end SmoothDynamics.Pesin
