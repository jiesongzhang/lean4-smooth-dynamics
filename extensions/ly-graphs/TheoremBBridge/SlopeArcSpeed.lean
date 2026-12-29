import TheoremBBridge.SlopeArcs
import RenormalisationCLT.Manifold.ChartMetric

/-!
# Unit speed controls both parameter maps

Along an embedded strong arc the length bound gives a Lipschitz
constant of one. The inverse arc parameter has Lipschitz constant
at most one under the pointwise fast noncontraction hypothesis.
-/

open Set Filter Metric Manifold Bundle RenormalisationCLT.Pesin
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d : ℕ} {M : Type} [MetricSpace M] [ChartedSpace V(d) M]
    [IsManifold I(d) ∞ M] [RiemannianBundle TX(d,M)]
    {α : ℝ} {f : C1PlusHolderDiffeo I(d) M α} {arc : M → ℝ → M}
    {L : ∀ x : M, Submodule ℝ (TangentSpace I(d) x)}

namespace StrongArcs

omit [IsManifold I(d) ∞ M] in
private theorem reparametrize {γ δ : ℝ → M} {s : ℝ} {g : ℝ → ℝ}
    (h : γ =ᶠ[𝓝 s] δ ∘ g) (hg : DifferentiableAt ℝ g s)
    (hd : MDifferentiableAt 𝓘(ℝ, ℝ) I(d) δ (g s)) :
    ‖velocity d γ s‖ = |deriv g s| * ‖velocity d δ (g s)‖ := by
  have hc (x y : M) (hy : x = y) (v : TangentSpace I(d) x) :
      ‖tangentSpaceCast I(d) x y v‖ = ‖v‖ := by subst y; rfl
  have he : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g s ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm 1) =
      deriv g s • ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (g s)).symm 1) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ g s 1 = deriv g s * 1
    rw [mul_one, fderiv_apply_one_eq_deriv]
  have hh : ‖velocity d γ s‖ = ‖velocity d (δ ∘ g) s‖ := by
    unfold velocity
    rw [h.mfderiv_eq]
    exact hc _ _ h.eq_of_nhds.symm _
  rw [hh,velocity,mfderiv_comp s hd hg.mdifferentiableAt,ContinuousLinearMap.comp_apply,
    he,map_smul,norm_smul,Real.norm_eq_abs]
  rfl

variable (D : StrongArcs d f arc L) {s : ℝ}

theorem back_deriv_le (hL : InvariantTangentLine d f L)
    (hu : ∀ z, 1 ≤ lineExpansion d f L z) (x : M) (hs : |s| < D.r) :
    ‖deriv (D.back x) s‖ ≤ 1 := by
  let y := f.toHomeomorph.symm x
  let b := D.back x s
  have hb : |b| ≤ D.r := D.back_mem x hs.le
  have he : arc x =ᶠ[𝓝 s] (⇑f ∘ arc y) ∘ D.back x := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hs)] with z hz
    exact (f.toHomeomorph.apply_symm_apply _).symm.trans (congrArg (⇑f) (D.back_eq x hz.le).symm)
  have h₁ := (D.smooth y b hb).mdifferentiableAt one_ne_zero
  have h₂ := f.holder.1.mdifferentiable one_ne_zero (arc y b)
  have hv : velocity d (⇑f ∘ arc y) b =
      mfderiv I(d) I(d) f (arc y b) (velocity d (arc y) b) := by
    rw [velocity,mfderiv_comp b h₂ h₁]
    rfl
  have hh := reparametrize he (D.back_diff x hs) (h₂.comp b h₁)
  rw [D.speed x _ hs.le] at hh
  change 1 = _ * ‖velocity d (⇑f ∘ arc y) b‖ at hh
  rw [hv,hL.norm_eq _ (D.tangent _ _ hb),D.speed _ _ hb,mul_one] at hh
  rw [Real.norm_eq_abs]
  exact (le_mul_of_one_le_right (abs_nonneg _) (hu _)).trans_eq hh.symm

theorem back_le (hL : InvariantTangentLine d f L)
    (hu : ∀ z, 1 ≤ lineExpansion d f L z) (x : M) (hs : |s| < D.r) :
    |D.back x s| ≤ |s| := by
  have h := (convex_Ioo (-D.r) D.r).norm_image_sub_le_of_norm_deriv_le
    (fun _ hz => D.back_diff x (abs_lt.mpr hz))
    (fun _ hz => D.back_deriv_le hL hu x (abs_lt.mpr hz))
    (show (0:ℝ) ∈ Ioo (-D.r) D.r from ⟨neg_neg_of_pos D.hr,D.hr⟩) (abs_lt.mp hs)
  simpa only [D.back_zero,sub_zero,one_mul,Real.norm_eq_abs] using h

variable [IsRiemannianManifold I(d) M]

theorem distance (x : M) {z : ℝ} (hs : |s| < D.r) (hz : |z| < D.r) :
    dist (arc x s) (arc x z) ≤ 1 * dist s z := by
  have hm (y : ℝ) : y ∈ ball (0 : ℝ) D.r ↔ |y| < D.r := by
    rw [Metric.mem_ball, Real.dist_eq,sub_zero]
  apply RenormalisationCLT.Manifold.dist_manifold_le_of_norm_mfderiv_ball (I := I(d))
    zero_le_one ((hm _).mpr hs) ((hm _).mpr hz)
  · exact fun y hy => (D.smooth x _ ((hm _).mp hy).le).contMDiffWithinAt
  · intro y hy
    let A := (mfderiv 𝓘(ℝ, ℝ) I(d) (arc x) y).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
    have hh : ‖A 1‖ = 1 := D.speed _ _ ((hm _).mp hy).le
    refine ContinuousLinearMap.opNorm_le_bound A zero_le_one (fun v => ?_)
    rw [show A v = v • A 1 by rw [← map_smul,smul_eq_mul,mul_one],norm_smul,hh,mul_one,one_mul]

/-- One half of the original domain suffices for all derivative
and distortion estimates, including both endpoints. -/
noncomputable def parameter : ArcParameter f.toHomeomorph.toEquiv arc where
  r := D.r / 2
  B := 1
  hr := half_pos D.hr
  hB := le_rfl
  origin := D.origin
  embedded x := (D.embedded x).mono
    (Icc_subset_Icc (neg_le_neg (half_lt_self D.hr).le) (half_lt_self D.hr).le)
  lip x _ _ hs hz := D.distance x (hs.trans_lt (half_lt_self D.hr))
    (hz.trans_lt (half_lt_self D.hr))
  back := D.back
  zero := D.back_zero
  inverse x _ hs := (D.back_eq x (hs.trans (half_lt_self D.hr).le)).symm
  diff x _ hs := D.back_diff x (hs.trans_lt (half_lt_self D.hr))

theorem unitSpeed (hL : InvariantTangentLine d f L) (hu : ∀ z, 1 ≤ lineExpansion d f L z) :
    UnitSpeed d D.parameter L where
  inside x _ hs := (D.back_le hL hu x (hs.trans_lt (half_lt_self D.hr))).trans hs
  smooth x _ hs := (D.smooth x _ (hs.trans (half_lt_self D.hr).le)).mdifferentiableAt one_ne_zero
  tangent x _ hs := D.tangent x _ (hs.trans (half_lt_self D.hr).le)
  speed x _ hs := D.speed x _ (hs.trans (half_lt_self D.hr).le)

end StrongArcs

end LedrappierYoung.StrongArc
