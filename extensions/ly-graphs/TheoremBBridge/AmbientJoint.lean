import TheoremBBridge.AmbientHausdorff
import TheoremBBridge.AmbientPatch

/-!
# Combining two word bounds with a centre patch

Choose the two observations first, on a common positive set. A long
fixed visit to the regular block gives the midpoint estimate. Within a
neighbourhood of a support point, one centre map and two word tests
suffice at all sufficiently small scales.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {p : Block X} {S E : Set X} {A B : Label X}
    {a b s χ d e : ℝ} {L J : ℝ≥0}

private theorem match_center (hl : LipschitzWith L T) {m n : ℕ}
    {u v B : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u*v ≤ 1/2)
    (hχ : χ ≤ s) (hw : ∀ x ∈ S, ∀ y, Names T p.read n x y →
      dist (T^[m] x) (T^[m] y) ≤ v * dist x y + scale (-s) n)
    {y z : X} (he : dist z y ≤ B * (2 * scale (-χ) n) + u * dist (T^[m] z) (T^[m] y))
    (h : Match S (scale (-χ) n)
      (Names T p.read n) y z) :
    dist z y < (4*B+2*u*(2*v+1+2*(L:ℝ)^m)+1) * scale (-χ) n := by
  obtain ⟨x, hx, hxy, x', _, hxz, hn⟩ := h
  have hscale : scale (-s) n ≤ scale (-χ) n :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg hχ) (Nat.cast_nonneg _))
  have h₁ := (hl.iterate m).dist_le_mul_of_le hxy.le
  have h₂ := (hl.iterate m).dist_le_mul_of_le hxz.le
  rw [NNReal.coe_pow] at h₁ h₂
  have h₃ := hw x hx x' hn
  rw [dist_comm (T^[m] x) (T^[m] x')] at h₃
  rw [dist_comm (T^[m] x') (T^[m] z)] at h₂
  have h₄ : dist x x' ≤ dist z y + 2 * scale (-χ) n := by
    linarith only [dist_triangle_right x x' y, dist_triangle x' z y, hxy, hxz]
  have h₅ : dist (T^[m] z) (T^[m] y) ≤
      v * dist z y + (2*v+1+2*(L:ℝ)^m) * scale (-χ) n := by
    linarith only [dist_triangle (T^[m] z) (T^[m] x') (T^[m] y),
      dist_triangle (T^[m] x') (T^[m] x) (T^[m] y), h₁, h₂, h₃,
      mul_le_mul_of_nonneg_left h₄ hv.le, hscale]
  linarith only [he, mul_le_mul_of_nonneg_left h₅ hu.le,
    mul_le_mul_of_nonneg_right huv (dist_nonneg (x := z) (y := y)), scale_pos (-χ) n]

variable [IsProbabilityMeasure μ] [BorelSpace X] [CompactSpace X] {m : ℕ}

theorem patch_test (H : CenterPatch μ T m)
    (G : ∀ b > 0, WordGrowth μ T b) (G' : ∀ b > 0, WordGrowth μ T.symm b)
    (ht : Ergodic T μ) (hl : LipschitzWith L T) (hj : LipschitzWith J T.symm) :
    ∃ (S : Set X) (P Q : Block X) (f : X → EuclideanSpace ℝ (Fin m)) (χ C : ℝ),
      MeasurableSet S ∧ 0 < μ S ∧ Measurable f ∧ (∀ x ∈ S, ‖f x‖ ≤ 4) ∧
      0 < χ ∧ 0 < C ∧ CenterTest T S P Q f χ C := by
  classical
  obtain ⟨Y, D, a, hY, hy, hD, ha, hchart⟩ := H
  obtain ⟨W,K,_,hW,hw,hK,hcost⟩ :=
    positive_cost_piece (μ := μ) MeasurableSet.univ (by simp) hY hy hD
  let b := a/2
  have hb : 0 < b := half_pos ha
  obtain ⟨P, U, c, s, _, hU, hu, hc, hs, hP⟩ := G b hb univ .univ (by simp)
  obtain ⟨Q, V, c', t, hVU, hV, hv, hc', ht', hQ⟩ := G' b hb U hU hu
  let χ := min s t
  let c₀ := max c c'
  have hc₀ : 0 < c₀ := hc.trans_le (le_max_left _ _)
  obtain ⟨l, hl', hμ⟩ := positive_hit ht hv hW hw
    (eventually_mul_scale_lt (show 0 < 2*K*c₀ by positivity) (sub_neg.mpr (half_lt_self ha)))
  let u := K * scale (-a) l
  let v := c₀ * scale b l
  have hu' : 0 < u := mul_pos hK (scale_pos _ _)
  have hv' : 0 < v := mul_pos hc₀ (scale_pos _ _)
  have huv : u*v ≤ 1/2 := by
    have h₁ : scale (b-a) l = scale b l * scale (-a) l := by
      rw [scale, scale, scale, ← Real.exp_add, mul_sub, mul_neg, sub_eq_add_neg]
    rw [h₁, show scale 0 l = 1 by simp [scale]] at hl'
    unfold u v
    linarith only [hl']
  let E := V ∩ (T^[l] ⁻¹' W)
  have hE : MeasurableSet E := hV.inter (ht.measurable.iterate l hW)
  obtain ⟨z, hz, hz'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hμ.ne'
    (show ∀ᵐ x ∂μ.restrict E, x ∈ (μ.restrict E).support from Measure.support_mem_ae)
  obtain ⟨hzY,hzK⟩ := hcost (T^[l] z) hz.2
  obtain ⟨O,f,B,hO,hzo,hf,hf',hB,hbound⟩ := hchart l z hzY
  have hpos := (Measure.mem_support_iff_forall z).mp hz' _ (hO.mem_nhds hzo)
  rw [Measure.restrict_apply hO.measurableSet] at hpos
  let S := O ∩ E
  let F := O.piecewise f (fun _ => 0)
  let C (N : ℝ≥0) := 4*B+2*u*(2*v+1+2*(N:ℝ)^l)+1
  refine ⟨S,P,Q,F,χ,max (C L) (C J),hO.measurableSet.inter hE,hpos,
    hf.measurable_piecewise continuous_zero.continuousOn hO.measurableSet, ?_,
    lt_min hs ht', lt_max_of_lt_left (by unfold C; positivity), ?_⟩
  · intro x hx
    rw [show F x = f x from piecewise_eq_of_mem _ _ _ hx.1]
    exact hf' x hx.1
  filter_upwards [hP l,hQ l] with n hn hn' x hx y hy h₁ h₂ he
  rw [show F x = f x from piecewise_eq_of_mem _ _ _ hx.1,
    show F y = f y from piecewise_eq_of_mem _ _ _ hy.1] at he
  let d₁ := dist (T^[l] y) (T^[l] x)
  let d₂ := dist (T.symm^[l] y) (T.symm^[l] x)
  have hle : dist y x ≤ B * (2 * scale (-χ) n) + u * max d₁ d₂ :=
    (hbound y hy.1 x hx.1).trans (add_le_add (mul_le_mul_of_nonneg_left he.le hB.le)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hzK (scale_pos _ _).le)
        (le_max_of_le_left dist_nonneg)))
  rcases max_choice d₁ d₂ with hd | hd
  · rw [hd] at hle
    refine lt_of_lt_of_le (match_center hl hu' hv' huv (min_le_left s t) ?_ hle h₁)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (scale_pos _ _).le)
    intro w hw w' he'
    exact (hn w (hVU hw.2.1) w' he').trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (scale_pos _ _).le) dist_nonneg) le_rfl)
  rw [hd] at hle
  refine lt_of_lt_of_le (match_center hj hu' hv' huv (min_le_right s t) ?_ hle h₂)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (scale_pos _ _).le)
  intro w hw w' he'
  exact (hn' w hw.2.1 w' he').trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (scale_pos _ _).le) dist_nonneg) le_rfl)

theorem patch_upper (H : CenterPatch μ T m)
    (G : ∀ b > 0, WordGrowth μ T b) (G' : ∀ b > 0, WordGrowth μ T.symm b)
    (ht : Ergodic T μ) (hi : Ergodic T.symm μ) (hl : LipschitzWith L T) (hj : LipschitzWith J T.symm)
    (hu : TerminalCost μ T d) (hs : TerminalCost μ T.symm e) :
    measureDimH μ ≤ ENNReal.ofReal (d + e + m) := by
  obtain ⟨_, _, _, _, _, _, hS, hpos, hf, hb, hχ, hC, h⟩ := patch_test H G G' ht hl hj
  exact h.upper hS hpos hf hb ht hi hj hχ hC hu hs

end InvariantGraphs.TwoSided.Counting
