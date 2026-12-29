import RenormalisationCLT.Pesin.Defs.Regularity
import SmoothDynamicsErgodic.Tangent
import SmoothDynamics.EntropyDimension

/-!
# Uniform eventual bounds on the vertical derivative

At a regular point every nonzero tangent vector has a forward rate.
A finite orthonormal basis of the kernel suffices to obtain a bound
for all its vectors simultaneously. Both the basis and the starting
time may depend on the point.
-/

open Filter MeasureTheory Module Bundle Manifold
open scoped Topology ContDiff Manifold
open SmoothDynamics.Frame SmoothDynamics.MatrixFlags SmoothDynamics.GrowthTransport
open RenormalisationCLT.Pesin

namespace InvariantGraphs

/-- A strict upper bound on all individual rates controls a sequence
of linear maps to possibly different normed spaces in operator norm. -/
theorem eventually_norm_le_exp_of_rates {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {W : ℕ → Type*} [∀ m, NormedAddCommGroup (W m)] [∀ m, NormedSpace ℝ (W m)]
    (T : ∀ m : ℕ, E →ₗ[ℝ] W m) {b r : ℝ} (hbr : b < r)
    (h : ∀ v : E, v ≠ 0 → ∃ q ≤ b, HasRate (fun m => ‖T m v‖) q) :
    ∀ᶠ m : ℕ in atTop, ∀ v : E, ‖T m v‖ ≤ Real.exp ((m : ℝ) * r) * ‖v‖ := by
  obtain ⟨s, hbs, hsr⟩ := exists_between hbr
  let B := stdOrthonormalBasis ℝ E
  have hb : ∀ᶠ m : ℕ in atTop, ∀ i, ‖T m (B i)‖ ≤ Real.exp ((m : ℝ) * s) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨q, hq, hr⟩ := h (B i) (B.orthonormal.ne_zero i)
    filter_upwards [hr.1, hr.tendsto_log_div.eventually_lt_const (hq.trans_lt hbs),
      eventually_gt_atTop 0] with m hp hm hm'
    rw [mul_comm]
    exact (Real.log_le_iff_le_exp hp).mp ((div_lt_iff₀ (Nat.cast_pos.mpr hm')).mp hm).le
  have hd := Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hsr))
  filter_upwards [hb, hd.eventually (eventually_ge_atTop (finrank ℝ E : ℝ))] with m hm hdim v
  have hscale : (finrank ℝ E : ℝ) * Real.exp ((m : ℝ) * s) ≤ Real.exp ((m : ℝ) * r) := by
    refine (mul_le_mul_of_nonneg_right hdim (Real.exp_pos _).le).trans ?_
    simp only [Function.comp_apply, ← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  calc
    ‖T m v‖ = ‖∑ i, B.repr v i • T m (B i)‖ := by
      conv_lhs => rw [← B.sum_repr v]
      simp only [map_sum, map_smul]
    _ ≤ ∑ i, ‖B.repr v i • T m (B i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (finrank ℝ E), Real.exp ((m : ℝ) * s) * ‖v‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, mul_comm]
      exact mul_le_mul (hm i) ((PiLp.norm_apply_le (B.repr v) i).trans_eq (B.repr.norm_map v))
        (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hscale (norm_nonneg _)

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type}
    [MetricSpace N] [ChartedSpace E(d) N] [IsManifold I(d) ∞ N]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
    [RiemannianBundle R(d,N)] [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)]
    {β b r : ℝ}

/-- The conull set does not depend on the tangent vector. -/
theorem ae_forward_tangent_rate (F : C1PlusHolderDiffeo I(d) N β)
    (ν : Measure N) [IsProbabilityMeasure ν] (he : Ergodic F ν) :
    ∀ᵐ z ∂ν, ∀ v : TangentSpace I(d) z, v ≠ 0 → ∃ q, HasRate (tangentNorm d F z v) q := by
  obtain ⟨g, hg₁, hg₂⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨g, hg₁.continuous, hg₂⟩
  let u := SmoothDynamics.Frame.choose d N
  let f := F.toHomeomorph.toEquiv
  have hf : ContMDiff I(d) I(d) 1 f := F.holder.1
  have hi : ContMDiff I(d) I(d) 1 f.symm := F.holder_symm.1
  let S : N ≃ᵐ N := ⟨f, he.measurable, hi.continuous.measurable⟩
  have hS : Ergodic S ν := he
  have hφ : Function.Semiconj (id : N → N) S f := fun _ => rfl
  obtain ⟨ha, hm, hl, hl'⟩ := gen_spec u f hf hi measurable_id ν
  filter_upwards [ae_flags hS (gen u f ∘ id) ha hm hl hl'] with z hz v hv
  obtain ⟨_, _, _, _, hr, _⟩ := hz
  obtain ⟨q, _, hq, _⟩ := hr (u.e z v) (mt (u.e z).map_eq_zero_iff.mp hv)
  exact ⟨q, (forward_rate_iff u hf hφ z v q).mp hq⟩

variable [MetricSpace M] [ChartedSpace E(k) M] [MeasurableSpace M] [BorelSpace M]
    {φ : M → N} {proj : N → M}

/-- At almost every point of the graph, all sufficiently long forward
derivatives restricted to the vertical kernel obey the same bound. -/
theorem ae_vertical_tangent_bound (F : C1PlusHolderDiffeo I(d) N β)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic F (μ.map φ))
    (hm : Continuous φ)
    (hvert : ∀ᵐ x ∂μ, ∀ q ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x), q ≤ b)
    (hbr : b < r) :
    ∀ᵐ x ∂μ, ∀ᶠ m : ℕ in atTop, ∀ v : TangentSpace I(d) (φ x),
      mfderiv I(d) I(k) proj (φ x) v = 0 →
      ‖mfderiv I(d) I(d) (F^[m]) (φ x) v‖ ≤ Real.exp ((m : ℝ) * r) * ‖v‖ := by
  let : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  have hr := ae_of_ae_map hm.measurable.aemeasurable (ae_forward_tangent_rate F (μ.map φ) he)
  filter_upwards [hr, hvert] with x hx hx'
  let V := LinearMap.ker (mfderiv I(d) I(k) proj (φ x)).toLinearMap
  let T := fun m : ℕ => (mfderiv I(d) I(d) (F^[m]) (φ x)).toLinearMap.comp V.subtype
  have h (v : V) (hv : v ≠ 0) : ∃ q ≤ b, HasRate (fun m => ‖T m v‖) q := by
    have hn : (v : TangentSpace I(d) (φ x)) ≠ 0 := mt Submodule.coe_eq_zero.mp hv
    obtain ⟨q, hq⟩ := hx v hn
    exact ⟨q, hx' q ⟨v, v.property, hn, hq⟩, hq⟩
  filter_upwards [eventually_norm_le_exp_of_rates T hbr h] with m hm v hv
  exact hm ⟨v, hv⟩

end InvariantGraphs
