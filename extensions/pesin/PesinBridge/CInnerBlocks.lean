import PesinBridge.CInnerSelection
import PesinBridge.WindowBirkhoff
import PesinBridge.WindowBlocking

/-!
# The inner radius of a finite backward tube

A pair whose distance at time -n is at most exp(-u n) stays inside any
prescribed finite backward tube up to that depth, once n is large. The
calculation uses local secants at a fixed block length. Backwards induction
ensures the local bound is available at every step, including blocks that
overlap the endpoint of the orbit segment.
-/

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace InvariantGraphs

variable {X : Type} [MetricSpace X] {f : X ≃ X} {K J : ℝ≥0}

private theorem inner_log_bound (hf : LipschitzWith K f) (hi : LipschitzWith J f.symm) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : X, x ≠ y →
      |Real.log (dist x y) - Real.log (dist (f.symm x) (f.symm y))| ≤ B := by
  let M := (K : ℝ) + (J : ℝ) + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (by positivity)
  have hpos : 0 < M := zero_lt_one.trans_le hM
  have hlog {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ M * b) :
      Real.log a - Real.log b ≤ Real.log M := by
    rw [sub_le_iff_le_add, ← Real.log_mul hpos.ne' hb.ne']
    exact Real.log_le_log ha h
  refine ⟨Real.log M, Real.log_nonneg hM, ?_⟩
  intro x y hxy
  have h₁ := dist_pos.mpr hxy
  have h₂ := dist_pos.mpr (f.symm.injective.ne hxy)
  rw [abs_sub_le_iff]
  constructor
  · apply hlog h₁ h₂
    have h := hf.dist_le_mul (f.symm x) (f.symm y)
    rw [f.apply_symm_apply, f.apply_symm_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by unfold M; linarith only [J.coe_nonneg]) h₂.le)
  · apply hlog h₂ h₁
    exact (hi.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_right
      (by unfold M; linarith only [K.coe_nonneg]) h₁.le)

private theorem inner_bootstrap {n : ℕ} {w L : ℕ → ℝ} {t δ D : ℝ}
    (ht : 0 ≤ t) (hpos : 0 < D) (hD : D ≤ δ) (hL : ∀ i, 0 < L i)
    (hprop : ∀ i, w (i+1) < D → w i ≤ L i * w (i+1))
    (hprod : ∀ i ≤ n, (∏ j ∈ Finset.Ico i n, L j) * w n < D * Real.exp (-t * i)) :
    ∀ i ≤ n, w i < δ * Real.exp (-t * i) := by
  intro i hi
  have hw : w i ≤ (∏ j ∈ Finset.Ico i n, L j) * w n := by
    induction hi using Nat.decreasingInduction with
    | self => simp
    | of_succ i hij ih =>
      have hsmall : w (i+1) < D := by
        have h := ih.trans_lt (hprod _ hij)
        exact h.trans_le (mul_le_of_le_one_right hpos.le
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr ht) (Nat.cast_nonneg _))))
      rw [Finset.prod_eq_prod_Ico_succ_bot hij, mul_assoc]
      exact (hprop i hsmall).trans (mul_le_mul_of_nonneg_left ih (hL i).le)
  exact (hw.trans_lt (hprod i hi)).trans_le (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {r u : ℝ}

set_option maxHeartbeats 1100000 in
/-- The distance at the far endpoint controls the entire orbit segment
for almost every starting center, uniformly over the second endpoint. -/
theorem ae_inner_exp_bound_of_local (he : Ergodic f μ)
    (hf : LipschitzWith K f) (hi : LipschitzWith J f.symm) (hr : 0 < r) (hru : r < u)
    (hloc : ∀ᵐ x ∂μ, ∀ᶠ m : ℕ in atTop, ∀ᶠ y in 𝓝 x,
      dist (f^[m] x) (f^[m] y) ≤ Real.exp ((m : ℝ) * r) * dist x y) :
    ∀ᵐ x ∂μ, ∀ t : ℝ, t < u → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ y : X,
      dist (f.symm^[n] x) (f.symm^[n] y) ≤ Real.exp (-u * n) →
      ∀ i ≤ n, dist (f.symm^[i] x) (f.symm^[i] y) < δ * Real.exp (-t * i) := by
  obtain ⟨a, hra, hau⟩ := exists_between hru
  obtain ⟨m, hm, ρ, hρ, g, hg, hint, hmean, hstep⟩ := inner_selection hf hra hloc
  obtain ⟨B, hB, hlog⟩ := inner_log_bound hf hi
  obtain ⟨C, _, hblock⟩ := windowBlocking hm hB
  have hmeas := hi.continuous.measurable
  let T : X ≃ᵐ X := ⟨f, he.measurable, hmeas⟩
  have hpres : MeasurePreserving f.symm μ μ := MeasurePreserving.symm T he.toMeasurePreserving
  have hiter := hpres.iterate m
  let A := g ∘ f.symm^[m]
  have hmean' : (∫ x, A x ∂μ) < a := by
    simp only [A, Function.comp_apply]
    rw [← integral_map hiter.measurable.aemeasurable hg.aestronglyMeasurable, hiter.map_eq]
    exact hmean
  let e := fun k : ℕ => 1 / ((k : ℝ) + 1)
  have hsum : ∀ᵐ x ∂μ, ∀ k : ℕ, ∃ G : ℝ, ∀ i n : ℕ, i ≤ n →
      ∑ j ∈ Finset.Ico i n, A (f.symm^[j] x) ≤ G + a * ((n : ℝ) - i) + e k * i := by
    refine ae_all_iff.mpr fun k => ?_
    obtain ⟨G, _, hG⟩ := window_birkhoff he hmeas (hg.comp hiter.measurable)
      (hiter.integrable_comp_of_integrable hint) hmean' (show 0 < e k by unfold e; positivity)
    exact hG.mono fun x hx => ⟨G x, hx⟩
  let D := ((J ^ (m-1) : ℝ≥0) : ℝ) + 1
  have hD : 0 < D := by unfold D; positivity
  filter_upwards [hsum] with x hx t ht δ hδ
  let s := max t 0
  have hs : s < u := max_lt ht (hr.trans hru)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < (u - s)/2 by linarith only [hs])
  have he' : 0 < e k := by unfold e; positivity
  obtain ⟨G, hG⟩ := hx k
  let b := min (u-a) (e k)
  have hb : 0 < b := lt_min (sub_pos.mpr hau) he'
  let R := min δ (ρ / D)
  have hR : 0 < R := lt_min hδ (div_pos hρ hD)
  have hlim : Tendsto (fun n : ℕ => Real.exp (C + G - b * n)) atTop (𝓝 0) := by
    simp_rw [sub_eq_add_neg, Real.exp_add]
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hb)).const_mul (Real.exp C * Real.exp G)
  filter_upwards [hlim.eventually_lt_const hR] with n hn y hy i hi'
  by_cases hxy : x = y
  · simp only [hxy, dist_self]
    positivity
  let w (l : ℕ) := dist (f.symm^[l] x) (f.symm^[l] y)
  have hw (l : ℕ) : 0 < w l := dist_pos.mpr ((f.symm.injective.iterate l).ne hxy)
  have hlogs (l : ℕ) : |Real.log (w l) - Real.log (w (l+1))| ≤ B := by
    simp only [w, Function.iterate_succ_apply']
    exact hlog _ _ ((f.symm.injective.iterate l).ne hxy)
  obtain ⟨L, hL, hprod, hlocal⟩ := hblock w (fun l => A (f.symm^[l] x)) hw hlogs
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left t 0)) (Nat.cast_nonneg i))) hδ.le)
  apply inner_bootstrap (w := w) (le_max_right t 0) hR (min_le_left δ (ρ / D)) hL _ _ i hi'
  · intro l hl
    apply hlocal
    let z := f.symm^[l] x
    let v := f.symm^[l] y
    have hclose : dist (f.symm^[m] z) (f.symm^[m] v) < ρ := by
      have hdist : dist (f.symm z) (f.symm v) < ρ / D := by
        simp only [w, Function.iterate_succ_apply'] at hl
        exact hl.trans_le (min_le_right _ _)
      have h := (hi.iterate (m-1)).dist_le_mul (f.symm z) (f.symm v)
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply,
        show (m-1).succ = m by omega] at h
      exact (h.trans (mul_le_mul_of_nonneg_right
        (show ((J ^ (m-1) : ℝ≥0) : ℝ) ≤ D from le_add_of_nonneg_right zero_le_one)
          dist_nonneg)).trans_lt ((lt_div_iff₀' hD).mp hdist)
    have h := hstep _ _ hclose
    have hcancel : Function.LeftInverse (⇑f) (⇑f.symm) := f.apply_symm_apply
    rw [hcancel.iterate m z, hcancel.iterate m v] at h
    simp only [w, Nat.add_comm l m, Function.iterate_add_apply]
    exact h
  · intro l hl
    refine ((mul_le_mul (hprod l n hl) hy (hw n).le (Real.exp_pos _).le)).trans_lt ?_
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hn (Real.exp_pos _))
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h₁ := mul_le_mul_of_nonneg_right (show b ≤ u-a from min_le_left _ _)
      (sub_nonneg.mpr (Nat.cast_le.mpr hl) : 0 ≤ (n : ℝ) - l)
    have h₂ := mul_le_mul_of_nonneg_right (show s + e k + b ≤ u by
      change e k < _ at hk
      linarith only [hk, show b ≤ e k from min_le_right _ _]) (Nat.cast_nonneg l : 0 ≤ (l : ℝ))
    linarith only [h₁, h₂, hG l n hl]

end InvariantGraphs
