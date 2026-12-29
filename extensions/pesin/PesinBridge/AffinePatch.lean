import PesinBridge.MatchedSections
import PesinBridge.UniformJacobian

/-!
# Uniform finite-time maps between transverse slices

Match the slow coordinates at the older end of a segment, then read both
endpoints in the affine chart. A single map handles every matched pair
on the same two sections. The determinant constant precedes the choice
of dynamical system, orbit, affine map and depth.
-/

open Set Metric MeasureTheory Filter Topology
open scoped NNReal ContDiff
open RenormalisationCLT.Pesin.Maldonado

noncomputable section

namespace SmoothDynamics.Pesin

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
    {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
    {C : LyapunovCharts T μ lam δ du ds} {w : M}
    {A : Coord du ds →L[ℝ] Coord du ds} {v p q : Coord du ds}

open ChartBA10 ParallelSections

/-- A map from the source section to the target section, with estimates
tested at the target. The determinant belongs to the forward map. -/
def PatchEstimate (A : Coord du ds →L[ℝ] Coord du ds) (v p q : Coord du ds)
    (R : Coord du ds → Coord du ds → Prop) (ε J : ℝ) : Prop :=
  ∃ e : Eu ds ≃ₜ Eu ds, ContDiff ℝ 1 e ∧ ContDiff ℝ 1 e.symm ∧
    ∀ y z, (A y + v).1 = (A p + v).1 → (A z + v).1 = (A q + v).1 → R y z →
      dist (e.symm (A z + v).2) (A y + v).2 ≤ ε ∧
      |cdet (fderiv ℝ e (e.symm (A z + v).2))| ≤ J ∧
      ∃ y', (A y' + v).1 = (A p + v).1 ∧ (A y' + v).2 = e.symm (A z + v).2 ∧ R y' y

set_option maxHeartbeats 1800000 in
/-- The orbit comparison only needs to hold through the chosen depth. -/
theorem exists_uniform_patch (hl : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (K β γ D : ℝ) (du ds : ℕ),
      0 < K⁻¹ - δ → 0 < β → 2 * δ < γ → 0 ≤ D →
      2 * δ / (1 - Real.exp (-lam + Real.sqrt δ)) + 1 / 2 ≤ 1 →
      ∃ J > (0 : ℝ), ∀ (T : M ≃ₜ M) (μ : Measure M) (C : LyapunovCharts T μ lam δ du ds),
      C.K = K → C.α₂ = β → ∀ w ∈ C.reg,
      ∀ (A : Coord du ds →L[ℝ] Coord du ds) (v p q : Coord du ds),
      ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ 1 / 4 → ∀ n : ℕ,
        PatchEstimate A v p q
          (fun y z => ∀ i ≤ n, ‖C.bwd w i y - C.bwd w i z‖ ≤ D * Real.exp (-γ * i))
          (2 * (Real.exp δ + δ)^n * (D * Real.exp (-γ * n))) J := by
  obtain ⟨d₁, hd₁, hf⟩ := exists_parallel_sections (M := M) hl
  obtain ⟨d₂, hd₂, hj⟩ := exists_uniform_det_bound (M := M) hl
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
  intro δ hδ K β γ D du ds hK hβ hγ hD hs
  have hγ' := (mul_pos (show (0:ℝ) < 2 by norm_num) hδ.1).trans hγ
  obtain ⟨J, hJ, hbound⟩ := hj δ ⟨hδ.1, (lt_min_iff.mp hδ.2).2⟩ K β γ (D+D)
    du ds hK hβ hγ' (add_nonneg hD hD)
  refine ⟨J, hJ, ?_⟩
  intro T μ C hc hβc w hw A v p q hA n
  obtain ⟨P⟩ := hf δ ⟨hδ.1, (lt_min_iff.mp hδ.2).1⟩ hs T μ du ds C A v hA
  obtain ⟨G⟩ := P.sheet hw p
  obtain ⟨H⟩ := P.sheet hw q
  obtain ⟨E⟩ := G.parameter n
  obtain ⟨B⟩ := H.parameter n
  refine ⟨E.e.symm.trans B.e, B.smooth.comp E.inverse, E.smooth.comp B.inverse, ?_⟩
  intro y z hy hz hpair
  obtain ⟨b, hab, hdist, hnear, htracks⟩ := E.matching B hw hδ.1.le hγ.le hD hy hz hpair
  have hread : (E.e.symm.trans B.e).symm (A z + v).2 = E.e b := by
    rw [← hab]
    change E.e (B.e.symm (B.e b)) = _
    rw [Homeomorph.symm_apply_apply]
  rw [hread, E.det_eq B b]
  have hdet := hbound T μ C hc hβc w hw A v P p q G H
    _ (G.mem n b) _ (H.mem n b) n (G.slope_eq H _ _) htracks
  rw [G.back, H.back] at hdet
  have hlabel := G.mem n b
  rw [P.level] at hlabel
  exact ⟨hdist, hdet, G.point n b, hlabel, (E.read b).symm, hnear⟩

end SmoothDynamics.Pesin
