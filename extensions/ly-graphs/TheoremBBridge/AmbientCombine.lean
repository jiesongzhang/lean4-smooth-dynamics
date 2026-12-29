import TheoremBBridge.AmbientTests

/-!
# Converting growth estimates into the ambient dimension bound

Choose a long fixed iterate m at which the plaque expansion dominates
the finite-name expansion. For a nearby matching pair, the errors from
changing endpoints are bounded by the Lipschitz constant of that fixed
iterate. This gives a uniform multiple of the initial radius.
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

private theorem local_match (hT : Measurable T) (hl : LipschitzWith L T) {m n : ℕ}
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u*v ≤ 1/2)
    (hχ : χ ≤ s) (hw : ∀ x ∈ S, ∀ y, Names T p.read n x y →
      dist (T^[m] x) (T^[m] y) ≤ v * dist x y + scale (-s) n)
    {y z : X} (he : dist z y ≤ u * dist (T^[m] z) (T^[m] y))
    (h : Match S (scale (-χ) n)
      (fun x x' => (centeredWord hT p.meas n).read x = (centeredWord hT p.meas n).read x') y z) :
    dist z y < (2*u*(2*v+1+2*(L:ℝ)^m)+1) * scale (-χ) n := by
  obtain ⟨x, hx, hxy, x', _, hxz, hn⟩ := h
  have hscale : scale (-s) n ≤ scale (-χ) n :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg hχ) (Nat.cast_nonneg _))
  have h₁ := (hl.iterate m).dist_le_mul_of_le hxy.le
  have h₂ := (hl.iterate m).dist_le_mul_of_le hxz.le
  rw [NNReal.coe_pow] at h₁ h₂
  have h₃ := hw x hx x' (fun j hj => congrFun hn ⟨j, Nat.lt_succ_of_le hj⟩)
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

variable [IsProbabilityMeasure μ]

theorem PlaqueExpansion.overlap (H : PlaqueExpansion μ T A a) (G : WordGrowth μ T b)
    (hab : b < a) (ht : Ergodic T μ) (hl : LipschitzWith L T)
    (hE : MeasurableSet E) (he : 0 < μ E) :
    ∃ (p : Block X) (S : Set X) (s : ℝ), S ⊆ E ∧ MeasurableSet S ∧ 0 < μ S ∧
      0 < s ∧ ∀ F ⊆ S, ∀ χ : ℝ, χ ≤ s → ∃ t : ℕ → ℝ, HasRate t (-χ) ∧
        LeafOverlap μ F A (centeredWord ht.measurable p.meas) (scale (-χ)) t := by
  obtain ⟨W, C, hW, hw, hC, h⟩ := H
  obtain ⟨D, K, _, hD, hd, hK, hcost⟩ := positive_cost_piece hE he hW hw hC
  have he' : 0 < μ (E ∩ W) := by
    rwa [measure_inter_conull (ae_iff.mp (show ∀ᵐ x ∂μ, x ∈ W from hw))]
  obtain ⟨p, U, c, s, hU, hm, hu, hc, hs, hword⟩ := G _ (hE.inter hW) he'
  obtain ⟨m, hm', hμ⟩ := positive_hit ht hu hD hd
    (eventually_mul_scale_lt (show 0 < 2*K*c by positivity) (sub_neg.mpr hab))
  let u := K * scale (-a) m
  let v := c * scale b m
  have hu' := mul_pos hK (scale_pos (-a) m)
  have hv' := mul_pos hc (scale_pos b m)
  have huv : u*v ≤ 1/2 := by
    have h₁ : scale (b-a) m = scale b m * scale (-a) m := by
      rw [scale, scale, scale, ← Real.exp_add, mul_sub, mul_neg, sub_eq_add_neg]
    rw [h₁, show scale 0 m = 1 by simp [scale]] at hm'
    unfold u v
    linarith only [hm']
  refine ⟨p, U ∩ (T^[m] ⁻¹' D), s, inter_subset_left.trans (hU.trans inter_subset_left),
    hm.inter (ht.measurable.iterate m hD), hμ, hs, ?_⟩
  intro F hF χ hχ
  have hpos : 0 < 2*u*(2*v+1+2*(L:ℝ)^m)+1 := by unfold u v; positivity
  have rate := (hasRate_const hpos).mul (scale_rate (-χ))
  rw [zero_add] at rate
  refine ⟨_, rate, ?_⟩
  filter_upwards [h m] with x hx hxF
  obtain ⟨V, hV, hlocal⟩ := hx
  refine ⟨V,hV,?_⟩
  filter_upwards [hword m] with n hn y hy z hz he₁ he₂ hmatch
  refine local_match ht.measurable hl hu' hv' huv hχ
    (fun w hw' => hn w (hF hw').1) ?_ hmatch
  exact (hlocal y ⟨(hU (hF hy.1).1).2, hy.2⟩ z ⟨(hU (hF hz.1).1).2, hz.2⟩ he₁ he₂).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hcost _ (hF hxF).2).2 (scale_pos _ _).le) dist_nonneg)

variable [CompactSpace X] [BorelSpace X]

theorem PlaqueExpansion.lower {a' b' : ℝ}
    (H : PlaqueExpansion μ T A a) (H' : PlaqueExpansion μ T.symm B a')
    (G : WordGrowth μ T b) (G' : WordGrowth μ T.symm b')
    (hab : b < a) (hab' : b' < a') (ht : Ergodic T μ) (hi : Ergodic T.symm μ)
    (hl : LipschitzWith L T) (hj : LipschitzWith J T.symm)
    (hd : ∀ᵐ x ∂μ, HasLocalDimension (A.law μ x) x d)
    (he : ∀ᵐ x ∂μ, HasLocalDimension (B.law μ x) x e) :
    ENNReal.ofReal (d + e) ≤ SmoothDynamics.GraphDimension.lowerHD μ := by
  refine le_iInf fun E => le_iInf₂ fun hE hμ => ?_
  obtain ⟨p, U, s, hU, hu, hu', hs, h₁⟩ := H.overlap G hab ht hl hE hμ
  obtain ⟨q, V, t, hV, hv, hv', htv, h₂⟩ := H'.overlap G' hab' hi hj hu hu'
  obtain ⟨_, h₃, h₄⟩ := h₁ V hV (min s t) (min_le_left _ _)
  obtain ⟨_, h₅, h₆⟩ := h₂ V (Subset.refl V) (min s t) (min_le_right _ _)
  exact (le_dimH_of_overlap ht hi p q hv hv' (lt_min hs htv) h₃ h₅ h₄ h₆ hd he).trans
    (dimH_mono (hV.trans hU))

end InvariantGraphs.TwoSided.Counting
