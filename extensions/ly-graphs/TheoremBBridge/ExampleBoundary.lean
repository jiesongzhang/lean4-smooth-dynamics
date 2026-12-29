import TheoremBBridge.ExampleRate
import TheoremBBridge.ExampleHaarGraphs
import TheoremBBridge.ExampleHaarSlice
import PesinBridge.PartialEntropy

/-!
# The critical cut on the Haar graphs

At the selected exponent the closed backward tubes contain small graph
segments. Membership in the fast leaf requires a strictly greater exponent.
Every segment contains points violating this stronger condition, even after
an arbitrary null set is discarded. Thus the two inclusions in
`SubordinateMod` are incompatible at this cut.
-/

open Filter Set MeasureTheory Real Topology
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c τ : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane} {g : X → X × Plane}

/-- The prefactor for backward tracking at the selected rate can be made
arbitrarily small by shrinking the initial graph segment, uniformly in its center. -/
theorem boundary_tube (h : GraphProperties F g a b c) (hc : 1 < c) (hl : c < lam)
    {R : ℝ} (hR : 0 < R) :
    ∃ ρ > (0 : ℝ), ∀ x : X, ∀ u : ℝ, |u| < ρ → g (E u x) ∈ Tube F.toEquiv (log c) R (g x) := by
  obtain ⟨_,C,_,_,hk⟩ := ambient_bounds h
  have he := (exponent_mem hc hl).1
  have hs : ∀ᶠ ρ : ℝ in 𝓝 0, C * ρ ^ exponent c < R :=
    (continuousAt_const.mul (continuous_rpow_const he.le).continuousAt).eventually_lt_const
      (by simpa only [Pi.mul_apply,zero_rpow he.ne',mul_zero] using hR)
  obtain ⟨ρ,hρ,hρ'⟩ := ((show ∀ᶠ z : ℝ in 𝓝[>] 0, z ∈ Ioo 0 1 from
    Ioo_mem_nhdsGT zero_lt_one).and (hs.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨ρ,hρ.1,fun x u hu n => ?_⟩
  have hp := zero_lt_one.trans one_lt_lam
  have hn : 0 < lam⁻¹ ^ n := by positivity
  have hle := pow_le_one₀ (n := n) (show 0 ≤ lam⁻¹ by positivity)
    (inv_le_one_of_one_le₀ one_lt_lam.le)
  have hi : |lam⁻¹ ^ n * u| < lam⁻¹ ^ n * ρ := by
    rw [abs_mul, abs_of_pos hn]
    exact mul_lt_mul_of_pos_left hu hn
  change dist (F.symm^[n] (g x)) (F.symm^[n] (g (E u x))) ≤ R * exp (-log c * n)
  rw [dist_comm,backward_graph h,backward_graph h,inverse_iterate_action hp T_E]
  have hv := (hk (T.symm^[n] x) _ (mul_pos hn hρ.1)
    ((mul_le_of_le_one_right hn.le hρ.2.le).trans hle)).2
  refine (le_ciSup (ambient_bounded h.continuous _ _) ⟨_,hi⟩).trans (hv.trans ?_)
  rw [Real.mul_rpow hn.le hρ.1.le,geometric_radius,mul_comm (exp _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hρ'.le (exp_pos _).le

/-- Faster tracking forces a linear bound on the initial height increment. -/
theorem fast_height_bound (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (hτ : log c ≤ τ) (x : X) (u : ℝ)
    (hy : sectionMap i c (E u x) ∈ FastLeaf F.toEquiv τ (sectionMap i c x)) :
    |height c (E u x) - height c x| ≤ π / (lam - c) * |u| := by
  by_contra! hgt
  have hex := scalar_excess_backward hc hl T_E (invariant_height hc) lip pi_pos.le x u
  obtain ⟨B,hB,hg⟩ := chart_comparison h
  obtain ⟨s,hs,C,_,he⟩ := hy
  obtain ⟨n,hn,hn'⟩ := (he.and (scalar_no_fast (zero_lt_one.trans hc) (sub_pos.mpr hgt)
    hex s (hτ.trans_lt hs) (B*C))).exists
  change dist (F.symm^[n] (sectionMap i c x)) (F.symm^[n] (sectionMap i c (E u x))) ≤
    C * exp (-s * n) at hn
  rw [backward_graph h,backward_graph h,dist_comm] at hn
  have hdist (y z : X) : |height c y - height c z| ≤
      dist (chartPoint (sectionMap i c y)) (chartPoint (sectionMap i c z)) := by
    rw [Prod.dist_eq]
    simp only [chartPoint,sectionMap,coords_embed,dist_axis]
    exact le_max_right _ _
  rw [mul_assoc] at hn'
  exact (not_lt_of_ge ((hdist _ _).trans ((hg _ _).1.trans
    (mul_le_mul_of_nonneg_left hn (zero_le_one.trans hB))))) hn'

/-- A countable family of translations suffices to detect the failure of
any prescribed slope bound on every unstable segment. -/
theorem rational_excess (hc : 1 < c) (hl : c < lam) (x : X) {r L : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L) :
    ∃ q : ℚ, |(q : ℝ)| < r ∧ L * |(q : ℝ)| < |height c (E q x) - height c x| := by
  obtain ⟨K,hK,hlo⟩ := uniform_witness hc hl
  have hbig := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr (exponent_mem hc hl).2)).eventually
    (eventually_gt_atTop (L/K))
  obtain ⟨ρ,hρ,hρ'⟩ := ((show ∀ᶠ z : ℝ in 𝓝[>] 0, z ∈ Ioo 0 (min r 1) from
    Ioo_mem_nhdsGT (lt_min hr one_pos)).and hbig).exists
  have hpos : L * ρ < K * ρ ^ exponent c := by
    rw [Real.rpow_sub hρ.1,Real.rpow_one,div_lt_div_iff₀ hK hρ.1] at hρ'
    rwa [mul_comm K]
  obtain ⟨t,ht,hsep⟩ := hlo x ρ hρ.1 (lt_min_iff.mp hρ.2).2.le
  have ho : IsOpen {v : ℝ | |v| < r ∧ L * |v| < |height c (E v x) - height c x|} :=
    (isOpen_lt continuous_abs continuous_const).inter
      (isOpen_lt (continuous_const.mul continuous_abs)
        (((continuous_height hc).comp (continuous_orbit x)).sub continuous_const).abs)
  exact Rat.denseRange_cast.exists_mem_open ho ⟨t,ht.trans (lt_min_iff.mp hρ.2).1,
    ((mul_le_mul_of_nonneg_left ht.le hL).trans_lt hpos).trans_le hsep⟩

/-- On the Haar graph, even the intersection of a critical tube with an
arbitrary conull set fails to lie in the fast leaf for almost every center.
All radii work on the same set of centers. -/
theorem ae_boundary_escape (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) {S : Set (X × Plane)}
    (hS : ∀ᵐ z ∂haar.map (sectionMap i c), z ∈ S) :
    ∀ᵐ z ∂haar.map (sectionMap i c), ∀ R : ℝ, 0 < R →
      ∃ w ∈ S, w ∈ Tube F.toEquiv (log c) R z ∧ w ∉ FastLeaf F.toEquiv (log c) z := by
  have hemb := MeasurableEmbedding.of_measurable_inverse h.continuous.measurable
    (isCompact_range h.continuous).isClosed.measurableSet measurable_fst
    (show Function.LeftInverse Prod.fst (sectionMap i c) from h.right_inverse)
  have hq : ∀ᵐ x ∂haar, ∀ q : ℚ, sectionMap i c (E q x) ∈ S :=
    ae_all_iff.mpr fun q => (line_preserves q).quasiMeasurePreserving.ae (hemb.ae_map_iff.mp hS)
  refine hemb.ae_map_iff.mpr ?_
  filter_upwards [hq] with x hx R hR
  obtain ⟨ρ,hρ,ht⟩ := boundary_tube h hc hl hR
  obtain ⟨q,hqr,hgt⟩ := rational_excess hc hl x hρ (div_nonneg pi_pos.le (sub_pos.mpr hl).le)
  exact ⟨_,hx q,ht x q hqr,fun hy => (not_lt_of_ge (fast_height_bound h hc hl le_rfl x q hy)) hgt⟩

/-- No label, measurable or otherwise, can meet the two subordination
conditions on a conull part of the critical graph. -/
theorem not_subordinate_boundary (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) {Y : Type*} (l : X × Plane → Y) :
    ¬SubordinateMod (haar.map (sectionMap i c)) F.toEquiv (log c) l := by
  let _ := (haar_graph h).probability
  rintro ⟨S,_,hS,hsub⟩
  obtain ⟨z,⟨hfast,R,hR,hatom⟩,hesc⟩ := (hsub.and (ae_boundary_escape h hc hl hS)).exists
  obtain ⟨w,hw,ht,hn⟩ := hesc R hR
  exact hn (hfast w hw (hatom ⟨ht,hw⟩))

/-- The critical cut admits no entropy value under the strict fast-leaf
and closed-tube convention of `HasFastEntropy`. -/
theorem not_hasFastEntropy_boundary (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (r : ℝ) :
    letI := (haar_graph h).probability
    ¬HasFastEntropy (haar.map (sectionMap i c)) F.toEquiv (log c) r := by
  intro hrate
  obtain ⟨_,_,_,l,hl'⟩ := hrate.exists_label
  exact not_subordinate_boundary h hc hl l hl'.sub

/-- In the first smooth example the excluded cut is `log a`, and in the
second it is `log b`. This is an obstruction to existence of a label,
independent of the proposed numerical entropy. -/
theorem skew_boundary (ha : 1 < a) (hab : a < b) (hb : b < lam) (i : Bool) (r : ℝ) :
    letI := (haar_skew ha hab hb i).probability
    ¬HasFastEntropy (haar.map (sectionMap i (if i then b else a)))
      (skewDiffeomorphism ha (ha.trans hab) i).toEquiv (log (if i then b else a)) r := by
  have hc : 1 < (if i then b else a) := by cases i; exact ha; exact ha.trans hab
  have hl : (if i then b else a) < lam := by cases i; exact hab.trans hb; exact hb
  exact not_hasFastEntropy_boundary (graph_properties ha hab hb i) hc hl r

end
end LedrappierYoung.CatModel
