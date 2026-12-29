import TheoremBBridge.SlopeLines
import TheoremBBridge.SlopeParameter

/-!
# The inverse arc derivative in unit-speed parameters

Differentiate the equality on the arc using the Riemannian tangent
norm at its actual endpoint. The chart of the inverse parameter need
only be differentiable. A small restriction keeps both endpoints in
the interior of the original interval.
-/

open Filter Set Manifold Bundle
open RenormalisationCLT.Pesin
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc

noncomputable section

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d : ℕ} {M : Type} [MetricSpace M] [ChartedSpace V(d) M]

def velocity (d : ℕ) {M : Type} [MetricSpace M] [ChartedSpace V(d) M] (γ : ℝ → M)
    (s : ℝ) : TangentSpace I(d) (γ s) :=
  mfderiv 𝓘(ℝ, ℝ) I(d) γ s ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm 1)

private theorem velocity_comp {γ : ℝ → M} {s : ℝ} {g : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g s) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I(d) γ (g s)) :
    velocity d (γ ∘ g) s = deriv g s • velocity d γ (g s) := by
  have he : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g s ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm 1) =
      deriv g s • ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (g s)).symm 1) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ g s 1 = deriv g s * 1
    rw [mul_one, fderiv_apply_one_eq_deriv]
  rw [velocity, mfderiv_comp s hγ hg.mdifferentiableAt, ContinuousLinearMap.comp_apply, he,
    map_smul]
  rfl

variable [RiemannianBundle TX(d,M)]

private theorem velocity_norm_germ {γ δ : ℝ → M} {s : ℝ}
    (h : γ =ᶠ[𝓝 s] δ) : ‖velocity d γ s‖ = ‖velocity d δ s‖ := by
  have hc (x y : M) (hy : x = y) (v : TangentSpace I(d) x) :
      ‖tangentSpaceCast I(d) x y v‖ = ‖v‖ := by subst y; rfl
  unfold velocity
  rw [h.mfderiv_eq]
  exact hc _ _ h.eq_of_nhds.symm _

variable [IsManifold I(d) ∞ M] {α : ℝ} {f : C1PlusHolderDiffeo I(d) M α}
    {arc : M → ℝ → M} {L : ∀ x : M, Submodule ℝ (TangentSpace I(d) x)}

/-- The chosen local arcs have unit speed in the fast direction and
their inverse parameters remain in the given arc domains. -/
structure UnitSpeed (d : ℕ) {M : Type} [MetricSpace M] [ChartedSpace V(d) M]
    [IsManifold I(d) ∞ M] [RiemannianBundle TX(d,M)]
    {f : M ≃ M} {arc : M → ℝ → M} (P : ArcParameter f arc)
    (L : ∀ x : M, Submodule ℝ (TangentSpace I(d) x)) : Prop where
  inside : ∀ x s, |s| ≤ P.r → |P.back x s| ≤ P.r
  smooth : ∀ x s, |s| ≤ P.r → MDifferentiableAt 𝓘(ℝ, ℝ) I(d) (arc x) s
  tangent : ∀ x s, |s| ≤ P.r → velocity d (arc x) s ∈ L (arc x s)
  speed : ∀ x s, |s| ≤ P.r → ‖velocity d (arc x) s‖ = 1

variable {P : ArcParameter f.toHomeomorph.toEquiv arc}

theorem UnitSpeed.derivative (h : UnitSpeed d P L) (hL : InvariantTangentLine d f L)
    (x : M) (s : ℝ) (hs : |s| < P.r) :
    |deriv (P.back x) s| * lineExpansion d f L (f.toHomeomorph.symm (arc x s)) = 1 := by
  let y := f.toHomeomorph.symm x
  let b := P.back x s
  have hb : |b| ≤ P.r := h.inside x s hs.le
  have hg : arc x =ᶠ[𝓝 s] (⇑f ∘ arc y) ∘ P.back x := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hs)] with z hz
    exact (f.toHomeomorph.apply_symm_apply _).symm.trans (congrArg (⇑f) (P.inverse _ _ hz.le))
  have hc := h.smooth y b hb
  have hdf := f.holder.1.mdifferentiable one_ne_zero (arc y b)
  have hu := velocity_norm_germ (d := d) hg
  rw [h.speed _ _ hs.le, velocity_comp (P.diff x s hs.le) (hdf.comp b hc), norm_smul,
    Real.norm_eq_abs] at hu
  have hv : velocity d (⇑f ∘ arc y) b =
      mfderiv I(d) I(d) f (arc y b) (velocity d (arc y) b) := by
    rw [velocity, mfderiv_comp b hdf hc]
    rfl
  change 1 = _ * ‖velocity d (⇑f ∘ arc y) b‖ at hu
  rw [hv, hL.norm_eq _ (h.tangent _ _ hb), h.speed _ _ hb, mul_one] at hu
  have hi : f.toHomeomorph.symm (arc x s) = arc y b := P.inverse _ _ hs.le
  rw [hi]
  exact hu.symm

namespace ArcParameter

variable {X : Type} [MetricSpace X] {T : X ≃ X} {γ : X → ℝ → X}

def restrict (P : ArcParameter T γ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ P.r) :
    ArcParameter T γ where
  r := r
  B := max 2 P.B
  hr := hr
  hB := P.hB.trans (le_max_right _ _)
  origin := P.origin
  embedded x := (P.embedded x).mono (Icc_subset_Icc (neg_le_neg hr') hr')
  lip x s z hs hz := (P.lip x s z (hs.trans hr') (hz.trans hr')).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  back := P.back
  zero := P.zero
  inverse x s hs := P.inverse x s (hs.trans hr')
  diff x s hs := P.diff x s (hs.trans hr')

end ArcParameter

end

end LedrappierYoung.StrongArc
