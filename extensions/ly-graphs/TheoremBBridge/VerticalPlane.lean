import TheoremBBridge.VerticalRates
import PesinBridge.DVerticalCharts

/-!
# Exhausting a vertical plane

Two different exponents already exhaust the restricted spectrum when
the kernel has dimension two. This argument works in the genuine tangent
spaces, without a trivialization of the vertical plane along the orbit.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

open InvariantGraphs InvariantGraphs.CenterProjective

variable {d k : ℕ} {N M : Type}
    [MetricSpace N] [ChartedSpace E(d) N]
    [MetricSpace M] [ChartedSpace E(k) M]
    {F : N ≃ N} {f : M ≃ M} {proj : N → M} {J : ∀ x : M, TangentSpace I(k) x → N}

variable [RiemannianBundle TX(d,N)] {z : N} {a b : ℝ}

theorem rate_add {u v : TangentSpace I(d) z}
    (hu : HasRate (tangentNorm d F z u) a) (hv : HasRate (tangentNorm d F z v) b)
    (hab : a < b) : HasRate (tangentNorm d F z (u + v)) b := by
  have ht := (hu.div hv).tendsto_zero (sub_neg.mpr hab)
  have hsmall : ∀ᶠ n in atTop, tangentNorm d F z u n ≤ tangentNorm d F z v n / 2 := by
    filter_upwards [ht.eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num), hv.1]
      with n hn hp
    have hh := (div_lt_iff₀ hp).mp hn
    linarith
  refine rate_of_sandwich hv (hasRate_const (show (0 : ℝ) < 2 by norm_num)) ?_ ?_
  · filter_upwards [hsmall] with n hn
    unfold tangentNorm at *
    rw [map_add]
    let A := mfderiv I(d) I(d) (F^[n]) z
    have hh := norm_sub_norm_le (A v) (A u + A v)
    rw [sub_add_cancel_right, norm_neg] at hh
    linarith only [hh, hn]
  · filter_upwards [hsmall] with n hn
    unfold tangentNorm at *
    rw [map_add]
    let A := mfderiv I(d) I(d) (F^[n]) z
    exact (norm_add_le _ _).trans (by linarith only [hn, norm_nonneg (A v)])

private theorem span_pair {P : Submodule ℝ (TangentSpace I(d) z)}
    [FiniteDimensional ℝ P] (hr : finrank ℝ P = 2)
    {u v : TangentSpace I(d) z} (hu : u ∈ P) (hv : v ∈ P)
    (hun : u ≠ 0) (hvn : v ≠ 0) (h1 : HasRate (tangentNorm d F z u) a)
    (h2 : HasRate (tangentNorm d F z v) b) (hab : a < b) :
    Submodule.span ℝ {u, v} = P := by
  have hl : LinearIndependent ℝ ![u, v] :=
    linearIndependent_fin2.mpr ⟨hvn, fun t => (nonparallel h2 h1 hun hab.ne t).symm⟩
  have hdim := finrank_span_eq_card hl
  rw [Matrix.range_cons_cons_empty, Fintype.card_fin] at hdim
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) (hdim.trans hr.symm)
  rintro w (rfl | hw)
  · exact hu
  · rw [mem_singleton_iff] at hw
    exact hw.symm ▸ hv

theorem rates_of_plane {P : Submodule ℝ (TangentSpace I(d) z)}
    [FiniteDimensional ℝ P] (hr : finrank ℝ P = 2)
    {u v : TangentSpace I(d) z} (hu : u ∈ P) (hv : v ∈ P)
    (hun : u ≠ 0) (hvn : v ≠ 0) (h1 : HasRate (tangentNorm d F z u) a)
    (h2 : HasRate (tangentNorm d F z v) b) (hab : a < b) :
    ∀ w ∈ P, w ≠ 0 → HasRate (tangentNorm d F z w) a ∨ HasRate (tangentNorm d F z w) b := by
  intro w hw hw'
  rw [← span_pair hr hu hv hun hvn h1 h2 hab] at hw
  obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hw
  by_cases hs : s = 0
  · rw [hs, zero_smul, add_zero] at hw' ⊢
    exact .inl (rate_smul h1 fun h => hw' (by rw [h, zero_smul]))
  right
  by_cases h : r = 0
  · rw [h, zero_smul, zero_add]
    exact rate_smul h2 hs
  exact rate_add (rate_smul h1 h) (rate_smul h2 hs) hab

theorem exhaust_vertical_plane
    (hr : finrank ℝ (LinearMap.ker (mfderiv I(d) I(k) proj z).toLinearMap) = 2)
    (ha : a ∈ verticalRates d k F proj z) (hb : b ∈ verticalRates d k F proj z)
    (hab : a < b) :
    verticalRates d k F proj z = {a, b} ∧ VerticalGrowth d k F proj z b := by
  let P := LinearMap.ker (mfderiv I(d) I(k) proj z).toLinearMap
  have : FiniteDimensional ℝ P := Module.finite_of_finrank_pos (by rw [show finrank ℝ P = 2 from hr]; decide)
  obtain ⟨u, hu, hun, h1⟩ := ha
  obtain ⟨v, hv, hvn, h2⟩ := hb
  have H := rates_of_plane (P := P) (u := u) (v := v) hr hu hv hun hvn h1 h2 hab
  constructor
  · ext t
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, hwn, ht⟩
      rcases H _ hw hwn with h | h
      · exact .inl (tendsto_nhds_unique ht.2 h.2)
      · exact .inr (tendsto_nhds_unique ht.2 h.2)
    · rintro (rfl | rfl)
      · exact ⟨u, hu, hun, h1⟩
      · exact ⟨v, hv, hvn, h2⟩
  · apply VerticalGrowth.of_individual
    intro w hw hwn
    rcases H _ hw hwn with h | h
    · exact ⟨a, hab.le, h⟩
    · exact ⟨b, le_rfl, h⟩

omit [RiemannianBundle TX(d,N)] in
/-- A surjective derivative from dimension d = k + 2 has a vertical plane. -/
theorem vertical_rank [IsManifold I(d) 1 N] [IsManifold I(k) 1 M]
    (hd : d = k + 2) (hp : Function.Surjective (mfderiv I(d) I(k) proj z)) :
    finrank ℝ (LinearMap.ker (mfderiv I(d) I(k) proj z).toLinearMap) = 2 := by
  let e := (VectorBundle.continuousLinearEquivAt ℝ E(d) TX(d,N) z).toLinearEquiv
  let l := (VectorBundle.continuousLinearEquivAt ℝ E(k) TX(k,M) (proj z)).toLinearEquiv
  let : FiniteDimensional ℝ (TangentSpace I(d) z) := e.symm.finiteDimensional
  let P := (mfderiv I(d) I(k) proj z).toLinearMap
  have h := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hp, finrank_top,
    e.finrank_eq, l.finrank_eq, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h
  exact Nat.add_left_cancel (h.trans hd)

/-- A maximal vertical exponent determines the growth of the restricted operator. -/
theorem opNorm_rate (h : VerticalGrowth d k F proj z b)
    (hb : b ∈ verticalRates d k F proj z) :
    HasRate (verticalOpNorm d k F proj z) b := by
  obtain ⟨v, hv, hn, hr⟩ := hb
  have hlo := hr.div (hasRate_const (norm_pos_iff.mpr hn))
  rw [sub_zero] at hlo
  have hle (m : ℕ) : tangentNorm d F z v m / ‖v‖ ≤ verticalOpNorm d k F proj z m := by
    let V := LinearMap.ker (mfderiv I(d) I(k) proj z).toLinearMap
    let T := (mfderiv I(d) I(d) (F^[m]) z).domRestrict V
    exact (div_le_iff₀ (norm_pos_iff.mpr hn)).mpr (T.le_opNorm (⟨v, hv⟩ : V))
  have hp := hlo.1.mono fun m hm => hm.trans_le (hle m)
  refine ⟨hp, tendsto_order.mpr ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · filter_upwards [hlo.2.eventually_const_lt hs, hlo.1] with m hm hm'
    exact hm.trans_le (mul_le_mul_of_nonneg_left (Real.log_le_log hm' (hle m)) (by positivity))
  · obtain ⟨t, ht, hts⟩ := exists_between hs
    filter_upwards [h t ht, hp, eventually_gt_atTop 0] with m hm hm' hm0
    have hlog := (Real.log_le_iff_le_exp hm').mpr hm
    rw [← div_eq_inv_mul]
    exact (div_lt_iff₀' (Nat.cast_pos.mpr hm0 : (0 : ℝ) < m)).mpr
      (hlog.trans_lt (mul_lt_mul_of_pos_left hts (Nat.cast_pos.mpr hm0)))

end
end LedrappierYoung.Vertical
