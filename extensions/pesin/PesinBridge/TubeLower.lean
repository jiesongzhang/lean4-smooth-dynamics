import PesinBridge.TubeGlobal
import PesinBridge.TubeClearance

/-!
# Lower bounds for the projection along an entire fast leaf

Return times depend only on the center and the tube parameters. The
same return controls all pairs in a prescribed tube around a fast point.
The inverse Lipschitz constant can depend on the point and the radius.
-/

open Filter Set MeasureTheory Topology
open scoped NNReal

namespace InvariantGraphs

variable {N M : Type*} [MetricSpace N] [MetricSpace M]

/-- A quantitative injectivity bound on one closed tube. -/
def TubeLower (F : N ≃ N) (proj : N → M) (t r C : ℝ) (z : N) : Prop :=
  ∀ y ∈ Tube F t r z, ∀ w ∈ Tube F t r z, dist y w ≤ C * dist (proj y) (proj w)

variable {F : N ≃ N} {f : M ≃ M} {proj : N → M} {t r C : ℝ} {z : N} {K k : ℝ≥0}

theorem TubeLower.mono {s D : ℝ} (h : TubeLower F proj t r C z) (hs : s ≤ r) (hD : C ≤ D) :
    TubeLower F proj t s D z :=
  fun y hy w hw => (h y (tube_mono hs hy) w (tube_mono hs hw)).trans
    (mul_le_mul_of_nonneg_right hD dist_nonneg)

/-- Compactness lets us quantify over both points in the tube. -/
theorem isGδ_tubeLower [CompactSpace N] (hF : Continuous F.symm) (hp : Continuous proj)
    (t r C : ℝ) : IsGδ {z | TubeLower F proj t r C z} := by
  have hT := isClosed_tube hF t r
  have hs : IsClosed {p : N × N × N | p.2.1 ∈ Tube F t r p.1 ∧ p.2.2 ∈ Tube F t r p.1} :=
    (hT.preimage (show Continuous (fun p : N × N × N => (p.1, p.2.1)) by fun_prop)).inter
      (hT.preimage (show Continuous (fun p : N × N × N => (p.1, p.2.2)) by fun_prop))
  have hu : IsClosed {p : N × N × N | dist p.2.1 p.2.2 ≤ C * dist (proj p.2.1) (proj p.2.2)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  convert isGδ_fiber_subset hs hu.isGδ using 1
  ext x
  constructor
  · rintro hx ⟨v, w⟩ ⟨hv, hw⟩
    exact hx v hv w hw
  · intro hx v hv w hw
    exact hx (v, w) ⟨hv, hw⟩

theorem measurableSet_tubeLower [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
    (hF : Continuous F.symm) (hp : Continuous proj) (t r C : ℝ) :
    MeasurableSet {z | TubeLower F proj t r C z} :=
  (isGδ_tubeLower hF hp t r C).measurableSet

/-- A late return places the center of the prescribed tube in one half
of the returning tube, with the contracted radius fitting in the other half. -/
theorem tubeLower_of_returns (hF : LipschitzWith K F) (hf : LipschitzWith k f.symm)
    (hfac : Function.Semiconj proj F f) (ht : 0 < t) (hr : 0 < r) (hc : 0 < C)
    (hret : ∃ᶠ n : ℕ in atTop, TubeLower F proj t r C (F.symm^[n] z)) :
    ∀ y ∈ FastLeaf F t z, ∀ R : ℝ, ∃ D : ℝ, 0 < D ∧ TubeLower F proj t R D y := by
  intro y hy R
  have hhalf := half_pos hr
  have hw : Tendsto (fun n : ℕ => Real.exp (-t * n)) atTop (𝓝 0) :=
    (Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos ht) (fun _ => le_rfl)).tendsto_atTop_zero
  have hsmall : ∀ᶠ n : ℕ in atTop, R * Real.exp (-t * n) < r / 2 :=
    (hw.const_mul R).eventually_lt_const (by simpa using hhalf)
  obtain ⟨n, hn, hy', hs⟩ :=
    (hret.and_eventually ((eventually_tube ht.le hhalf hy).and hsmall)).exists
  have hsub (v : N) (hv : v ∈ Tube F t R y) : F.symm^[n] v ∈ Tube F t r (F.symm^[n] z) :=
    tube_mono (add_halves r).le (tube_add hy' (tube_mono hs.le (tube_tail hv n)))
  have hleft : Function.LeftInverse (⇑F) (⇑F.symm) := F.apply_symm_apply
  have hi : Function.Semiconj proj F.symm f.symm :=
    hfac.inverses_right F.apply_symm_apply f.left_inv
  let A : ℝ := ↑(K ^ n) * (C * ↑(k ^ n))
  refine ⟨max 1 A, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro v hv w hw'
  have h₁ := (hF.iterate n).dist_le_mul (F.symm^[n] v) (F.symm^[n] w)
  rw [hleft.iterate n v, hleft.iterate n w] at h₁
  have h₂ := hn _ (hsub v hv) _ (hsub w hw')
  rw [hi.iterate_right n v, hi.iterate_right n w] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left ((hf.iterate n).dist_le_mul (proj v) (proj w)) hc.le)
  refine (h₁.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))).trans ?_
  rw [← mul_assoc C, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

variable [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {ν : Measure N} [IsFiniteMeasure ν]

/-- Countably many radius and constant tests suffice for every point of
the fast leaf and every tube radius. No ergodicity is needed. -/
theorem ae_tubeLower_all_radii (hν : MeasurePreserving F.symm ν ν)
    (hF : LipschitzWith K F) (hf : LipschitzWith k f.symm)
    (hp : Continuous proj) (hfac : Function.Semiconj proj F f) (ht : 0 < t) :
    ∀ᵐ z ∂ν, (∃ r C : ℝ, 0 < r ∧ 0 < C ∧ TubeLower F proj t r C z) →
      ∀ y ∈ FastLeaf F t z, ∀ R : ℝ, ∃ C : ℝ, 0 < C ∧ TubeLower F proj t R C y := by
  have hi : Continuous F.symm := hF.continuous.homeoOfEquivCompactToT2.symm.continuous
  have hret : ∀ᵐ z ∂ν, ∀ q : ℚ, ∀ D : ℕ, TubeLower F proj t q D z →
      ∃ᶠ n : ℕ in atTop, TubeLower F proj t q D (F.symm^[n] z) :=
    ae_all_iff.mpr fun q => ae_all_iff.mpr fun D =>
      hν.conservative.ae_mem_imp_frequently_image_mem
        (measurableSet_tubeLower hi hp t q D).nullMeasurableSet
  filter_upwards [hret] with z hz h
  obtain ⟨r, C, hr, hc, hlocal⟩ := h
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hr
  obtain ⟨D, hD⟩ := exists_nat_gt C
  exact tubeLower_of_returns hF hf hfac ht hq (hc.trans hD)
    (hz q D (hlocal.mono hqr.le hD.le))

/-- Almost every center with a local lower bound passes such a bound
to every point of its fast leaf. -/
theorem ae_tubeLower_fastLeaf (hν : MeasurePreserving F.symm ν ν)
    (hF : LipschitzWith K F) (hf : LipschitzWith k f.symm)
    (hp : Continuous proj) (hfac : Function.Semiconj proj F f) (ht : 0 < t) :
    ∀ᵐ z ∂ν, (∃ r C : ℝ, 0 < r ∧ 0 < C ∧ TubeLower F proj t r C z) →
      ∀ y ∈ FastLeaf F t z, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ TubeLower F proj t r C y := by
  filter_upwards [ae_tubeLower_all_radii hν hF hf hp hfac ht] with z hz h y hy
  obtain ⟨D, hD, hbound⟩ := hz h y hy 1
  exact ⟨1, D, zero_lt_one, hD, hbound⟩

end InvariantGraphs
