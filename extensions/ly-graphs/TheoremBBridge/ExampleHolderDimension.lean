import TheoremBBridge.ExampleHolderStrip

/-!
# Exact box dimensions of the two projective graphs

For every sufficiently small radius, the minimum number of ambient balls
times the cube of the radius is comparable to its distinguished Hölder
power. Thus the covering exponent has an ordinary limit, and the upper
and lower box dimensions coincide.
-/

open Real Set Filter Metric
open scoped ENNReal Topology
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open SmoothDynamics.GraphPacking

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c : ℝ} {F : X × Plane ≃ₜ X × Plane} {i : Bool}

/-- The scalar graph net transports to the projective section with a
constant change of scale on the compact affine patch. -/
theorem graph_cover_upper (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) :
    ∃ C > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ 1 →
      (minCoverCard (range (sectionMap i c)) r : ℝ) * r ^ 3 ≤ C * r ^ exponent c := by
  classical
  obtain ⟨K,hK,hg⟩ := chart_comparison h
  obtain ⟨B,hB,hb⟩ := height_holder hc hl
  obtain ⟨hp,hp'⟩ := exponent_mem hc hl
  have hK' := zero_lt_one.trans_le hK
  refine ⟨(1+B)/4 * (2*K)^3,by positivity,fun r hr hr' => ?_⟩
  let s := r / (2*K)
  have hs : 0 < s := by unfold s; positivity
  have hscale : s * (2*K) = r := div_mul_cancel₀ _ (by positivity)
  have hscale' : K * (2*s) = r := by rw [← hscale]; ring
  have hs' : 2*s ≤ r := (le_mul_of_one_le_left (by positivity) hK).trans_eq hscale'
  obtain ⟨S,hS,hsur⟩ := scalar_cover hB.le hp.le hp'.le hb hs (hs'.trans hr')
  have hmin : minCoverCard (range (sectionMap i c)) r ≤ S.card := by
    refine (minCoverCard_le (F := S.image (sectionMap i c)) ?_).trans Finset.card_image_le
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,hxy⟩ := hsur x
    refine ⟨_,Finset.mem_image_of_mem (sectionMap i c) hy,(hg x y).2.trans ?_⟩
    have he : dist (chartPoint (sectionMap i c x)) (chartPoint (sectionMap i c y)) =
        dist (x,height c x) (y,height c y) := by
      rw [Prod.dist_eq,Prod.dist_eq (x := (x,height c x))]
      simp only [chartPoint,sectionMap,coords_embed,dist_axis,Real.dist_eq]
    rw [he]
    exact (mul_le_mul_of_nonneg_left hxy hK'.le).trans_eq hscale'
  calc
    _ ≤ (S.card : ℝ) * r ^ 3 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmin) (by positivity)
    _ = (S.card : ℝ) * s ^ 3 * (2*K) ^ 3 := by rw [mul_assoc,← mul_pow,hscale]
    _ ≤ ((1+B)/4 * s ^ exponent c) * (2*K) ^ 3 :=
      mul_le_mul_of_nonneg_right hS (by positivity)
    _ ≤ _ := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow hs.le (by linarith) hp.le) (by positivity)

/-- The minimum cardinality is computed using arbitrary ambient centers
and closed balls in the global product metric. -/
theorem graph_box_limit (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) :
    Tendsto (fun r : ℝ => log (minCoverCard (range (sectionMap i c)) r) / -log r)
      (𝓝[>] 0) (𝓝 (3 - exponent c)) := by
  obtain ⟨k,hk,hlo⟩ := graph_cover_lower h
  obtain ⟨K,hK,hhi⟩ := graph_cover_upper h hc hl
  let N (r : ℝ) := (minCoverCard (range (sectionMap i c)) r : ℝ)
  have hlim := log_limit_of_power_sandwich (w := fun r => N r * r ^ 3) hk hK
    (fun r hr hr' => ⟨hlo r hr hr',hhi r hr hr'⟩)
  refine ((tendsto_const_nhds (x := (3:ℝ))).sub hlim).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hpos : 0 < N r * r ^ 3 :=
    (mul_pos hk (rpow_pos_of_pos hr.1 _)).trans_le (hlo r hr.1 hr.2.le)
  have hn : 0 < N r := pos_of_mul_pos_left hpos (pow_pos hr.1 _).le
  change 3 - log (N r * r ^ 3) / log r = log (N r) / -log r
  rw [log_mul hn.ne' (pow_pos hr.1 _).ne',log_pow]
  have hlog := (log_neg hr.1 hr.2).ne
  push_cast
  field_simp
  ring

/-- Both the critical lower covering exponent and the upper logarithmic
covering exponent equal `3 - log c / log lam`. -/
theorem graph_box_dimensions (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) :
    lowerBoxDim (range (sectionMap i c)) = ENNReal.ofReal (3 - exponent c) ∧
    limsup (fun r : ℝ => ENNReal.ofReal
      (log (minCoverCard (range (sectionMap i c)) r) / -log r)) (𝓝[>] 0) =
        ENNReal.ofReal (3 - exponent c) := by
  have hlim := ENNReal.tendsto_ofReal (graph_box_limit h hc hl)
  rw [lowerBoxDim_eq_liminf (isCompact_range h.continuous).totallyBounded]
  exact ⟨hlim.liminf_eq,hlim.limsup_eq⟩

/-- The graph with the larger selected vertical exponent has the
strictly smaller box dimension, despite identical vertical spectra. -/
theorem two_graph_box_dimensions (ha : 1 < a) (hab : a < b) (hb : b < lam) :
    lowerBoxDim (range (sectionMap false a)) = ENNReal.ofReal (3 - exponent a) ∧
    lowerBoxDim (range (sectionMap true b)) = ENNReal.ofReal (3 - exponent b) ∧
    lowerBoxDim (range (sectionMap true b)) < lowerBoxDim (range (sectionMap false a)) := by
  obtain ⟨h₁,h₂,_,hab',hb'⟩ := two_graphs ha hab hb
  have hd₁ := (graph_box_dimensions h₁ ha (hab.trans hb)).1
  have hd₂ := (graph_box_dimensions h₂ (ha.trans hab) hb).1
  refine ⟨hd₁,hd₂,?_⟩
  rw [hd₁,hd₂]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (sub_lt_sub_left hab' _)

end
end LedrappierYoung.CatModel
