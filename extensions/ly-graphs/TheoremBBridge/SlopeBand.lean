import TheoremBBridge.SlopeDerivative
import TheoremBBridge.SpectrumVolumeRank

/-!
# A fast disk consists exactly of the strictly faster exponents

Transport the endpoint of each inverse derivative isometrically to
the initial tangent space. The finite-band growth lemma then applies
directly, including for vectors having several nonzero components.
-/

open Set Filter MeasureTheory Manifold Bundle Module InvariantGraphs
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport RenormalisationCLT.Pesin
open scoped Topology ContDiff

namespace LedrappierYoung

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {M W : Type} [MetricSpace M] [MeasurableSpace M] [ChartedSpace E(d) M]
    [IsManifold I(d) ∞ M] [RiemannianBundle TX(d,M)]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {T : M ≃ᵐ M} {x : M} {lam : Fin k → ℝ}
    {V : Fin k → Submodule ℝ (TangentSpace I(d) x)}

omit [IsManifold I(d) ∞ M] in
theorem TangentRates.backward_band (H : TangentRates d T x lam V)
    (q : ∀ y : M, W ≃ₗᵢ[ℝ] TangentSpace I(d) y)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    (hl : Function.Injective lam) (S : Finset (Fin k)) (v : TangentSpace I(d) x)
    (hv : v ∈ ⨆ i ∈ S, V i) (hn : v ≠ 0) :
    ∃ i ∈ S, HasRate (tangentNorm d T.symm x v) (-lam i) := by
  let F := fun n : ℕ => T.symm^[n]
  let e := fun n : ℕ => (q (F n x)).symm.trans (q x)
  let P := fun n : ℕ =>
    (e n).toContinuousLinearEquiv.toContinuousLinearMap.comp (mfderiv I(d) I(d) (F n) x)
  have hp (n : ℕ) : Function.Injective (P n) := by
    have h₁ : Function.LeftInverse (⇑T) (⇑T.symm) := T.apply_symm_apply
    have h₂ : Function.LeftInverse (⇑T.symm) (⇑T) := T.symm_apply_apply
    let R : M ≃ M := ⟨F n, T^[n], h₁.iterate n, h₂.iterate n⟩
    have h := InvariantTangentLine.left_derivative (T := R) (hi.iterate n) (hf.iterate n) x
    intro u w he
    have he' := (e n).injective he
    exact (h _).symm.trans
      ((congrArg (mfderiv I(d) I(d) R.symm (R x)) he').trans (h _))
  have he (n : ℕ) (w : TangentSpace I(d) x) : ‖P n w‖ = tangentNorm d T.symm x w n :=
    (e n).norm_map _
  have hrate (i : Fin k) (w : TangentSpace I(d) x) (hw : w ∈ V i) (hw' : w ≠ 0) :
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖P n w‖) atTop (𝓝 (-lam i)) := by
    simp only [he]
    exact (((H.test i w).mp hw).resolve_left hw').2.2
  obtain ⟨i, hi', hr⟩ := band_rate hp (neg_injective.comp hl) hrate hv hn
  simp only [he] at hr
  refine ⟨i, hi', .of_forall fun n => ?_, hr⟩
  rw [← he]
  exact norm_pos_iff.mpr (fun hz => hn (hp n (hz.trans (map_zero _).symm)))

variable {α t : ℝ} {L : ImmersedLeaf I(d) M α}

/-- At a regular point both the strict cut and the tangent range are
independent of parametrization, even when the cut equals an exponent. -/
theorem TangentRates.disk_eq_band (H : TangentRates d T x lam V)
    (q : ∀ y : M, W ≃ₗᵢ[ℝ] TangentSpace I(d) y)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    (hl : Function.Injective lam) (h : FastDisk I(d) T.toEquiv t x L) :
    LinearMap.range (show E(L.dim) →ₗ[ℝ] TangentSpace I(d) x from
        (mfderiv 𝓘(ℝ, E(L.dim)) I(d) L.param 0).toLinearMap) =
      ⨆ i, ⨆ (_ : t < lam i), V i := by
  let D := LinearMap.range (show E(L.dim) →ₗ[ℝ] TangentSpace I(d) x from
        (mfderiv 𝓘(ℝ, E(L.dim)) I(d) L.param 0).toLinearMap)
  let B := ⨆ i, ⨆ (_ : t < lam i), V i
  let S := Finset.univ.filter (fun i => lam i ≤ t)
  let C := ⨆ i ∈ S, V i
  have hsu : B ⊔ C = ⊤ := by
    apply top_unique
    rw [← H.total]
    refine iSup_le fun i => ?_
    rcases lt_or_ge t (lam i) with ht | ht
    · exact le_sup_of_le_left (le_iSup₂_of_le i ht le_rfl)
    · exact le_sup_of_le_right
        (le_iSup₂_of_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩) le_rfl)
  have hB : B ≤ D := by
    refine iSup₂_le fun i ht v hv => (h.tangent v).mpr ?_
    obtain ⟨r, hr, hr'⟩ := exists_between ht
    refine ⟨r, hr, 1, zero_le_one, ?_⟩
    rcases (H.test i v).mp hv with rfl | ⟨_, hneg⟩
    · refine .of_forall fun n => ?_
      rw [map_zero, norm_zero, one_mul]
      exact (Real.exp_pos _).le
    · simp only [one_mul]
      exact hneg.eventually_le_exp (neg_lt_neg hr')
  refine le_antisymm (fun v hv => ?_) hB
  obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp
    (show v ∈ B ⊔ C by rw [hsu]; exact Submodule.mem_top)
  by_cases hn : w = 0
  · rwa [hn, add_zero]
  obtain ⟨i, hs, hr⟩ := H.backward_band q hf hi hl S w hw hn
  have hd : w ∈ D := by simpa only [add_sub_cancel_left] using D.sub_mem hv (hB hz)
  obtain ⟨r, hr', K, _, hK⟩ := (h.tangent w).mp hd
  have hb := hr.le_of_bounded (hasRate_exp (-r)) (show 0 < max K 1 from
    one_pos.trans_le (le_max_right _ _)) (by
      filter_upwards [hK] with n hn'
      exact hn'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  exact ((neg_lt_neg ((Finset.mem_filter.mp hs).2.trans_lt hr')).not_ge hb).elim

end LedrappierYoung
