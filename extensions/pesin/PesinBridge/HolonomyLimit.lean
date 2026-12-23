import PesinBridge.GapHolonomy

/-!
# Limits on full transverse sections

Finite comparisons converge uniformly whenever the exact relation is
total with one fixed exponential bound. Matching is unique even among
partners allowed an arbitrary exponential prefactor.
-/

open Set Metric Filter MeasureTheory
open scoped ContDiff NNReal
open RenormalisationCLT.Pesin.Maldonado

noncomputable section

namespace SmoothDynamics.Pesin

variable {du ds : ℕ} {a b K δ σ : ℝ}

open MeasureTheory.Measure

namespace GapSequence

variable {S : GapSequence du ds a b K δ} {t D D' J : ℝ} {u v : Eu du}

theorem Tracks.symm {n : ℕ} {p q : Coord du ds} (h : S.Tracks t D n p q) :
    S.Tracks t D n q p := by
  intro i hi
  rw [norm_sub_rev]
  exact h i hi

theorem Tracks.mono {n : ℕ} {p q : Coord du ds} (h : S.Tracks t D n p q) (hd : D ≤ D') :
    S.Tracks t D' n p q :=
  fun i hi => (h i hi).trans (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le)

/-- The same approximation works for all pairs of points on these
two sections. -/
theorem approximate (S : GapSequence du ds a b K δ)
    (h : UniformPatches du ds a b K δ S.β t D J) (u v : Eu du) {r : ℝ} (hr : 0 < r) :
    ∃ e : Eu ds ≃ₜ Eu ds, ∀ x y, (∀ n, S.Tracks t D n (u,x) (v,y)) →
      dist y (e x) < r := by
  obtain ⟨n, hn⟩ := (h r hr).exists
  obtain ⟨e, _, _, he⟩ := hn S rfl (ContinuousLinearMap.id ℝ (Coord du ds)) 0 (v,0) (u,0)
    (by simp)
  refine ⟨e.symm, ?_⟩
  intro x y hxy
  have h' := (he (v,y) (u,x) (by simp) (by simp) (hxy n).symm).1
  rw [dist_comm]
  simpa using h'.trans_lt (half_lt_self hr)

theorem partner_unique
    (h : ∀ D ≥ (0 : ℝ), ∃ J > (0 : ℝ), UniformPatches du ds a b K δ S.β t D J)
    {x y z : Eu ds} (hy : ∀ n, S.Tracks t D n (u,x) (v,y))
    (hz : ∀ n, S.Tracks t D' n (u,x) (v,z)) : y = z := by
  obtain ⟨_, _, hh⟩ := h (max 0 (max D D')) (le_max_left _ _)
  by_contra hne
  obtain ⟨e, he⟩ := S.approximate hh u v (half_pos (dist_pos.mpr hne))
  have h₁ := he x y fun n => (hy n).mono (le_max_of_le_right (le_max_left _ _))
  have h₂ := he x z fun n => (hz n).mono (le_max_of_le_right (le_max_right _ _))
  exact (not_lt.mpr (dist_triangle_right y z (e x)))
    ((add_lt_add h₁ h₂).trans_eq (add_halves _))

theorem continuous_partner (h : UniformPatches du ds a b K δ S.β t D J)
    {f : Eu ds → Eu ds} (hf : ∀ x n, S.Tracks t D n (u,x) (v,f x)) :
    Continuous f := by
  apply continuous_of_uniform_approx_of_continuous
  intro U hU
  obtain ⟨r, hr, hsub⟩ := uniformity_basis_dist.mem_iff.mp hU
  obtain ⟨e, he⟩ := S.approximate h u v hr
  exact ⟨e, e.continuous, fun x => hsub (he x _ (hf x))⟩

/-- Quantitative distortion for arbitrary subsets, via inner regularity
on Borel supersets. -/
theorem volume_partner (h : UniformPatches du ds a b K δ S.β t D J)
    {f : Eu ds ≃ₜ Eu ds} (hf : ∀ x n, S.Tracks t D n (u,x) (v,f x))
    (κ : Measure (Eu ds)) [IsAddHaarMeasure κ] (U : Set (Eu ds)) :
    κ (f '' U) ≤ ENNReal.ofReal J * κ U := by
  let B := toMeasurable κ U
  have hm : MeasurableSet (f '' B) := by
    rw [f.image_eq_preimage_symm]
    exact f.symm.continuous.measurable (measurableSet_toMeasurable κ U)
  refine (measure_mono (image_mono (subset_toMeasurable κ U) :
    f '' U ⊆ f '' B)).trans ?_
  rw [hm.measure_eq_iSup_isCompact κ]
  refine iSup_le fun V => iSup_le fun hv => iSup_le fun hc => ?_
  have hsub : f.symm '' V ⊆ B := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hv hy
    simpa using hx
  have hκ : κ (f.symm '' V) ≤ κ U := (measure_mono hsub).trans_eq (MeasureTheory.measure_toMeasurable U)
  refine (h.volume κ (hc.image f.symm.continuous) hc ?_).trans (mul_le_mul_right hκ _)
  refine Frequently.of_forall fun n =>
    ⟨S, ContinuousLinearMap.id ℝ (Coord du ds), 0, (u,0), (v,0), rfl, by simp, ?_⟩
  intro y hy
  refine ⟨(u,f.symm y), (v,y), by simp, by simp, ?_, by simp, ?_⟩
  · simpa using (mem_image_of_mem f.symm hy)
  · simpa using hf (f.symm y) n

end GapSequence

end SmoothDynamics.Pesin
