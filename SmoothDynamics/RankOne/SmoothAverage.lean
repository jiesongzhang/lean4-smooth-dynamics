/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth averages of continuously varying smooth maps

The integration variable belongs to a topological space. All derivatives
are taken only in the Euclidean variable. The product rule and compactness
allow a parameter-dependent weight to be inserted before integration.
-/

@[expose] public section

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

universe u

variable {G : Type*} [TopologicalSpace G] {E F V W : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The parameter is continuous in every spatial derivative. Smoothness
in the parameter is deliberately absent from the hypotheses. -/
structure SmoothSlices (f : G → E → F) : Prop where
  /-- Smoothness at a fixed parameter. -/
  smooth : ∀ g, ContDiff ℝ ∞ (f g)
  /-- Joint continuity in the parameter and the point. -/
  joint : ∀ n, Continuous (fun p : E × G ↦ iteratedFDeriv ℝ n (f p.2) p.1)

namespace SmoothSlices

variable {f : G → E → F}

/-- Continuity is the degree zero condition. -/
theorem continuous (h : SmoothSlices f) : Continuous (fun p : E × G ↦ f p.2 p.1) := by
  have h₀ := (continuousMultilinearCurryFin0 ℝ E F).continuous.comp (h.joint 0)
  simpa only [Function.comp_def, iteratedFDeriv_zero_eq_comp,
    LinearIsometryEquiv.apply_symm_apply] using h₀

/-- Spatial differentiation preserves continuous dependence. -/
theorem deriv (h : SmoothSlices f) : SmoothSlices (fun g ↦ fderiv ℝ (f g)) := by
  refine ⟨fun g ↦ (h.smooth g).fderiv_right (by simp), fun n ↦ ?_⟩
  have h₁ := (continuousMultilinearCurryRightEquiv' ℝ n E F).continuous.comp (h.joint (n + 1))
  simpa only [Function.comp_def, iteratedFDeriv_succ_eq_comp_right,
    LinearIsometryEquiv.apply_symm_apply] using h₁

/-- Composition on the spatial side by a fixed linear map. -/
theorem precomp (h : SmoothSlices f) (L : V →L[ℝ] E) :
    SmoothSlices (fun g ↦ f g ∘ L) := by
  refine ⟨fun g ↦ (h.smooth g).comp L.contDiff, fun n ↦ ?_⟩
  have hc : Continuous (fun p : V × G ↦ (L p.1, p.2)) :=
    (L.continuous.comp continuous_fst).prodMk continuous_snd
  simp_rw [L.iteratedFDeriv_comp_right (h.smooth _) _ (by simp : (n : ℕ∞ω) ≤ ∞)]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin n ↦ L)).continuous.comp
    ((h.joint n).comp hc)

/-- A change of the indexing space needs only continuity. -/
theorem reindex {A : Type*} [TopologicalSpace A] (h : SmoothSlices f)
    {j : A → G} (hj : Continuous j) : SmoothSlices (fun a ↦ f (j a)) :=
  ⟨fun a ↦ h.smooth (j a), fun n ↦
    (h.joint n).comp (continuous_fst.prodMk (hj.comp continuous_snd))⟩

/-- Differentiate the two slots in succession. At no step is it
necessary to differentiate the indexing parameter. -/
theorem bilinear (B : F →L[ℝ] V →L[ℝ] W)
    {g : G → E → V} (hf : SmoothSlices f) (hg : SmoothSlices g) :
    SmoothSlices (fun a x ↦ B (f a x) (g a x)) := by
  refine ⟨fun a ↦ B.isBoundedBilinearMap.contDiff.comp₂ (hf.smooth a) (hg.smooth a), ?_⟩
  intro n
  induction n generalizing F V W with
  | zero =>
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E W).symm.continuous.comp
      ((B.continuous.comp hf.continuous).clm_apply hg.continuous)
  | succ n ih =>
    let R := fun a x ↦ B.precompR E (f a x) (fderiv ℝ (g a) x)
    let L := fun a x ↦ B.precompL E (fderiv ℝ (f a) x) (g a x)
    have he (a : G) : fderiv ℝ (fun x ↦ B (f a x) (g a x)) = R a + L a := by
      funext x
      exact B.fderiv_of_bilinear ((hf.smooth a).differentiable (by simp) x)
        ((hg.smooth a).differentiable (by simp) x)
    have hR (a : G) : ContDiff ℝ ∞ (R a) :=
      (B.precompR E).isBoundedBilinearMap.contDiff.comp₂ (hf.smooth a) (hg.deriv.smooth a)
    have hL (a : G) : ContDiff ℝ ∞ (L a) :=
      (B.precompL E).isBoundedBilinearMap.contDiff.comp₂ (hf.deriv.smooth a) (hg.smooth a)
    have hadd (p : E × G) : iteratedFDeriv ℝ n (R p.2 + L p.2) p.1 =
        iteratedFDeriv ℝ n (R p.2) p.1 + iteratedFDeriv ℝ n (L p.2) p.1 :=
      iteratedFDeriv_add_apply ((hR _).contDiffAt.of_le (by simp))
        ((hL _).contDiffAt.of_le (by simp))
    simp_rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, he, hadd]
    exact (continuousMultilinearCurryRightEquiv' ℝ n E W).symm.continuous.comp
      ((ih (B.precompR E) hf hg.deriv).add (ih (B.precompL E) hf.deriv hg))

/-- A jointly smooth function gives a family of smooth slices, for
instance when translating a smooth bump in group coordinates. -/
theorem of_contDiff {b : V → E → F}
    (hb : ContDiff ℝ ∞ (fun p : E × V ↦ b p.2 p.1)) : SmoothSlices b := by
  refine ⟨fun v ↦ hb.comp (contDiff_id.prodMk (contDiff_const (c := v))), ?_⟩
  intro n
  induction n generalizing F with
  | zero =>
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp hb.continuous
  | succ n ih =>
    have h : ContDiff ℝ ∞ (Function.uncurry fun p : E × V ↦ b p.2) :=
      hb.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have hd : ContDiff ℝ ∞ (fun p : E × V ↦ fderiv ℝ (b p.2) p.1) :=
      h.fderiv contDiff_fst (by simp)
    simp_rw [iteratedFDeriv_succ_eq_comp_right]
    exact (continuousMultilinearCurryRightEquiv' ℝ n E F).symm.continuous.comp
      (ih (b := fun v ↦ fderiv ℝ (b v)) hd)

variable [T2Space G] [MeasurableSpace G] [OpensMeasurableSpace G] {K : Set G}
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

/-- Differentiate a compact average in the spatial variable. -/
theorem hasFDerivAt_integral (h : SmoothSlices f) (hK : IsCompact K) (x : E) :
    HasFDerivAt (fun y ↦ ∫ g in K, f g y ∂μ) (∫ g in K, fderiv ℝ (f g) x ∂μ) x :=
  hasFDerivAt_integral_of_continuousOn_fderiv (F := fun y g ↦ f g y) univ_mem
    hK hK.measurableSet hK.measure_ne_top (Subset.refl _) h.continuous.continuousOn
    (fun g _ ↦ ((h.smooth g).differentiable (by simp)).differentiableOn)
    h.deriv.continuous.continuousOn

/-- A compact average is smooth. Bounds on all spatial derivatives
follow on compact products from joint continuity. -/
theorem contDiff_integral [FiniteDimensional ℝ E] (h : SmoothSlices f) (hK : IsCompact K) :
    ContDiff ℝ ∞ (fun y ↦ ∫ g in K, f g y ∂μ) := by
  let := FiniteDimensional.proper ℝ E
  rw [contDiff_iff_contDiffAt]
  intro x
  have hb (n : ℕ) : ∃ C : ℝ, ∀ y ∈ ball x 1, ∀ g ∈ K,
      ‖iteratedFDeriv ℝ n (f g) y‖ ≤ C := by
    obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod hK).exists_bound_of_continuousOn
      (h.joint n).continuousOn
    exact ⟨C, fun y hy g hg ↦ hC (y, g) ⟨ball_subset_closedBall hy, hg⟩⟩
  let C := fun n ↦ (hb n).choose
  have ht : HasFTaylorSeriesUpToOn ∞ (fun y ↦ ∫ g in K, f g y ∂μ)
      (fun y n ↦ ∫ g in K, ftaylorSeries ℝ (f g) y n ∂μ) (ball x 1) := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (F := fun y g ↦ f g y)
      (p := fun y g ↦ ftaylorSeries ℝ (f g) y) (bound := fun n _ ↦ C n) isOpen_ball
      ?_ ?_ (fun _ _ ↦ integrableOn_const hK.measure_ne_top) ?_
    · intro y _ n _
      have hc : Continuous (fun g ↦ iteratedFDeriv ℝ n (f g) y) :=
        (h.joint n).comp (continuous_const.prodMk continuous_id)
      exact hc.continuousOn.aestronglyMeasurable_of_subset_isCompact hK
        hK.measurableSet (Subset.refl _)
    · filter_upwards [ae_restrict_mem hK.measurableSet] with g hg
      exact fun y hy n _ ↦ (hb n).choose_spec y hy g hg
    · exact Eventually.of_forall fun g ↦ (h.smooth g).ftaylorSeries.hasFTaylorSeriesUpToOn _
  exact ht.contDiffOn.contDiffAt (ball_mem_nhds x zero_lt_one)

/-- Compact support may move with the parameter, provided a single
compact set works on a neighborhood of each point. -/
theorem contDiff_integral_of_local_support [FiniteDimensional ℝ E] (h : SmoothSlices f)
    (hs : ∀ x : E, ∃ K : Set G, IsCompact K ∧ ∀ᶠ y in 𝓝 x, ∀ g ∉ K, f g y = 0) :
    ContDiff ℝ ∞ (fun y ↦ ∫ g, f g y ∂μ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨S, hS, he⟩ := hs x
  refine (h.contDiff_integral μ hS).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [he] with y hy
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hy).symm

end SmoothSlices

section Weight

variable {G : Type*} [TopologicalSpace G] {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : G → E → F} {κ : G → ℝ}

/-- Separate the parameters of the weight and the action. -/
theorem SmoothSlices.weighted {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : G → P → ℝ} (h : SmoothSlices f) (hk : SmoothSlices k) :
    SmoothSlices (fun g (z : P × E) ↦ k g z.1 • f g z.2) :=
  SmoothSlices.bilinear (ContinuousLinearMap.lsmul ℝ ℝ)
    (hk.precomp (ContinuousLinearMap.fst ℝ P E)) (h.precomp (ContinuousLinearMap.snd ℝ P E))

/-- Multiplication by a continuous weight in the integration variable. -/
theorem SmoothSlices.weight (h : SmoothSlices f) (hk : Continuous κ) :
    SmoothSlices (fun g x ↦ κ g • f g x) := by
  have hc : SmoothSlices (fun (r : ℝ) (_ : E) ↦ r) := SmoothSlices.of_contDiff contDiff_snd
  exact SmoothSlices.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (hc.reindex hk) h

variable [T2Space G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

/-- The derivative of a weighted average is the average of the spatial derivatives. -/
theorem SmoothSlices.hasFDerivAt_weighted_integral (h : SmoothSlices f)
    (hk : Continuous κ) (hs : HasCompactSupport κ) (x : E) :
    HasFDerivAt (fun y ↦ ∫ g, κ g • f g y ∂μ) (∫ g, κ g • fderiv ℝ (f g) x ∂μ) x := by
  have hz (g : G) (hg : g ∉ tsupport κ) : κ g = 0 := image_eq_zero_of_notMem_tsupport hg
  have he (y : E) : (∫ g in tsupport κ, κ g • f g y ∂μ) = ∫ g, κ g • f g y ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg ↦ by rw [hz g hg, zero_smul]
  have hd (g : G) : fderiv ℝ (fun y ↦ κ g • f g y) x = κ g • fderiv ℝ (f g) x :=
    (((h.smooth g).differentiable (by simp) x).hasFDerivAt.const_smul (κ g)).fderiv
  have hi : (∫ g in tsupport κ, κ g • fderiv ℝ (f g) x ∂μ) =
      ∫ g, κ g • fderiv ℝ (f g) x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg ↦ by rw [hz g hg, zero_smul]
  simpa only [hd, he, hi] using (h.weight hk).hasFDerivAt_integral μ hs x

end Weight

end SmoothDynamics.RankOne
