import TheoremBBridge.Spectrum
import LedrappierYoung.SpectralGrowth
import LedrappierYoung.Slack

/-!
# Measurable tests for contraction on an entire spectral band

In a measurable orthonormal basis only finitely many vectors have
to be tested. The test absorbs a point-dependent projection bound.
It also applies if the band has rank zero.
-/

open MeasureTheory ErgodicTheory Set Filter SmoothDynamics.GrowthTransport
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung.Excess

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {d k m : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

private theorem of_basis {e : Fin m → V} (ho : Orthonormal ℝ e)
    {C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (L : V →L[ℝ] V) (ht : ∀ i, ((m : ℝ) + 1) * C * ‖L (e i)‖ ≤ b)
    (w : EuclideanSpace ℝ (Fin m)) :
    C * ‖L (synth e w)‖ ≤ b * ‖synth e w‖ := by
  have h : 0 < (m : ℝ) + 1 := by positivity
  have h₁ (i : Fin m) : C * ‖L (w i • e i)‖ ≤ b / ((m : ℝ) + 1) * ‖w‖ := by
    rw [map_smul, norm_smul, mul_left_comm, mul_comm _ ‖w‖]
    have he : C * ‖L (e i)‖ ≤ b / ((m : ℝ) + 1) := by
      rw [le_div_iff₀' h, ← mul_assoc]
      exact ht i
    exact mul_le_mul (PiLp.norm_apply_le w i) he (by positivity) (norm_nonneg _)
  rw [norm_synth ho, synth_apply, map_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hC).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => h₁ i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (div_nonneg hb h.le)).trans_eq (mul_div_cancel₀ b h.ne')

/-- The signed time function can run in either direction. -/
theorem band_test (R : RegularSplitting μ T A U k lam E rank) (I : Finset (Fin k))
    (j : ℕ → ℤ) {C : X → ℝ} (hC : Measurable C) (hc : ∀ x, 1 ≤ C x)
    {a : ℝ} (hr : ∀ x ∈ U, ∀ v ∈ (⨆ i ∈ I, E i x), v ≠ 0 →
        ∃ t < -a, Tendsto (fun n => Real.log ‖mat (cocycleZ A T (j n) x) v‖ / (n : ℝ))
          atTop (𝓝 t)) :
    ∃ P : ℕ → X → Prop, (∀ n, MeasurableSet {x | P n x}) ∧
      (∀ᵐ x ∂μ, ∀ᶠ n in atTop, P n x) ∧
      ∀ n x, x ∈ U → P n x → ∀ v ∈ (⨆ i ∈ I, E i x),
        C x * ‖mat (cocycleZ A T (j n) x) v‖ ≤ scale (-a) n * ‖v‖ := by
  let F := R.frame I
  have G := R.band I
  let L (n : ℕ) (x : X) := mat (cocycleZ A T (j n) x)
  let P (n : ℕ) (x : X) :=
    ∀ i, ((rank I : ℝ) + 1) * C x * ‖L n x (F.e x i)‖ ≤ scale (-a) n
  refine ⟨P, ?_, ?_, ?_⟩
  · intro n
    simp only [P, ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    have hm₀ := (matrix_apply_measurable (measurable_cocycleZ (T := T) G.meas (j n))).comp
      (measurable_id.prodMk (F.meas i))
    have hm : Measurable (fun x => L n x (F.e x i)) := hm₀
    exact measurableSet_le ((measurable_const.mul hC).mul hm.norm) measurable_const
  · filter_upwards [R.full] with x hx
    apply eventually_all.mpr
    intro i
    have ho := F.basis x (G.rank x hx)
    have hv : F.e x i ∈ (⨆ i ∈ I, E i x) := by
      rw [← ho.2]
      exact Submodule.subset_span (mem_range_self i)
    have hn := ho.1.ne_zero i
    obtain ⟨t, ht, hr⟩ := hr x hx _ hv hn
    have hp : HasRate (fun n => ‖L n x (F.e x i)‖) t := by
      refine ⟨.of_forall fun n => norm_pos_iff.mpr fun h => hn ?_, ?_⟩
      · exact cocycleZ_injective G.det T x (j n) (h.trans (map_zero (L n x)).symm)
      simpa only [L, div_eq_inv_mul] using hr
    have hpos : 0 < ((rank I : ℝ) + 1) * C x :=
      mul_pos (by positivity) (zero_lt_one.trans_le (hc x))
    exact rate_le_scale ((hasRate_const hpos).mul hp) (by rwa [zero_add])
  intro n x hx hx' v hv
  have hb := G.rank x hx
  obtain ⟨w, hw⟩ := (show v ∈ LinearMap.range (synth (F.e x)).toLinearMap from
    by rwa [F.range_eq hb])
  change synth (F.e x) w = v at hw
  rw [← hw]
  exact of_basis (F.basis x hb).1 (zero_le_one.trans (hc x)) (scale_pos _ _).le
    (L n x) hx' w

end LedrappierYoung.Excess
