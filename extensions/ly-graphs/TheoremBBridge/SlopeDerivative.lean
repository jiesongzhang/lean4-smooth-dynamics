import TheoremBBridge.SlopeFrame
import TheoremBBridge.SpectrumVolumeOrbit

/-!
# The actual derivative in smooth isometric coordinates

A smooth global trivialization gives a linear cocycle over the base.
For a C² map its three columns are C¹ in any fixed basis, hence uniformly
Lipschitz on the compact manifold. No smoothness of the three invariant
line fields is needed for this argument.
-/

open Filter Set Manifold Bundle
open InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open RenormalisationCLT.Pesin
open scoped Topology ContDiff NNReal

namespace LedrappierYoung.StrongArc

noncomputable section

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d : ℕ} {M W : Type} [MetricSpace M] [ChartedSpace V(d) M]
    [IsManifold I(d) ∞ M] [RiemannianBundle TX(d,M)]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- An isometric tangent trivialization, smooth in both directions. -/
structure SmoothFrame (d : ℕ) (M W : Type) [MetricSpace M] [ChartedSpace V(d) M]
    [IsManifold I(d) ∞ M] [RiemannianBundle TX(d,M)]
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  q : ∀ x : M, W ≃ₗᵢ[ℝ] TangentSpace I(d) x
  section_smooth : ∀ w, ContMDiff I(d) I(d).tangent 1
    (fun x : M => (⟨x, q x w⟩ : TangentBundle I(d) M))
  inverse_smooth : ContMDiff I(d).tangent 𝓘(ℝ, W) 1
    (fun v : TangentBundle I(d) M => (q v.1).symm v.2)

private theorem lipschitz_normed [CompactSpace M]
    [IsContinuousRiemannianBundle V(d) TX(d,M)] [IsRiemannianManifold I(d) M]
    {g : M → W} (hg : ContMDiff I(d) 𝓘(ℝ, W) 1 g) : ∃ K, LipschitzWith K g := by
  suffices h : LocallyLipschitz g by
    obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_univ
      h.locallyLipschitzOn
    exact ⟨K, lipschitzOnWith_univ.mp hK⟩
  intro z
  obtain ⟨S, hS, hs, A, hA, ha⟩ := riemannian_chart (d := d) z
  let e := chartAt V(d) z
  have hc := (contMDiffAt_iff.mp (hg z)).2
  change ContDiffWithinAt ℝ 1 (g ∘ e.symm) (range id) (e z) at hc
  rw [range_id, contDiffWithinAt_univ] at hc
  obtain ⟨K, U, hU, hK⟩ := hc.exists_lipschitzOnWith
  have he : ContinuousAt e z := e.continuousAt (mem_chart_source V(d) z)
  refine ⟨⟨K * A, by positivity⟩, S ∩ e ⁻¹' U, inter_mem hS (he hU),
    LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro x ⟨hx, hu⟩ y ⟨hy, hv⟩
  have h := hK.dist_le_mul (e x) hu (e y) hv
  simp only [Function.comp_apply, e.left_inv (hs hx), e.left_inv (hs hy)] at h
  exact (h.trans (mul_le_mul_of_nonneg_left (ha _ hx _ hy).1 K.coe_nonneg)).trans_eq
    (mul_assoc _ _ _).symm

private theorem three_columns {X : Type} [MetricSpace X] (b : H ≃L[ℝ] W)
    (A : X → W ≃L[ℝ] W) (h : ∀ w : W, ∃ K, LipschitzWith K (fun x => A x w)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y w, ‖w‖ = 1 → ‖A y w - A x w‖ ≤ L * dist x y := by
  choose K hK using fun i => h (b (axis i))
  let C := ‖b.symm.toContinuousLinearMap‖
  have hC : 0 ≤ C := norm_nonneg _
  refine ⟨C * K 0 + C * K 2 + C * K 1, by positivity, fun x y w hw => ?_⟩
  let p := b.symm w
  have hp : ‖p‖ ≤ C := (b.symm.toContinuousLinearMap.le_opNorm w).trans_eq
    (by rw [hw, mul_one])
  let G := (A y).toContinuousLinearMap - (A x).toContinuousLinearMap
  have hterm (a : ℝ) (ha : |a| ≤ ‖p‖) (i : Fin 3) :
      ‖a • G (b (axis i))‖ ≤ C * K i * dist x y := by
    have hb := (hK i).dist_le_mul y x
    rw [dist_eq_norm, dist_comm] at hb
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (ha.trans hp) hb (norm_nonneg _) hC
  have he : w = p.1.1 • b (axis 0) + p.1.2 • b (axis 2) + p.2 • b (axis 1) := by
    have hrep : p = p.1.1 • axis 0 + p.1.2 • axis 2 + p.2 • axis 1 := by
      ext <;> simp [axis]
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, ← hrep, b.apply_symm_apply]
  obtain ⟨h₀, h₂, h₁⟩ := Axes.components p
  change ‖G w‖ ≤ _
  rw [he, map_add, map_add, map_smul, map_smul, map_smul, add_mul, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hterm _ h₀ 0) (hterm _ h₂ 2))) (hterm _ h₁ 1))

namespace SmoothFrame

variable [FiniteDimensional ℝ W] {α : ℝ} (Q : SmoothFrame d M W)
    (f : C1PlusHolderDiffeo I(d) M α)

/-- The matrix of the derivative acts in one fixed model space. -/
def action (x : M) : W ≃L[ℝ] W := by
  let a : W →L[ℝ] W := (Q.q (f x)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((mfderiv I(d) I(d) f x).comp (Q.q x).toContinuousLinearEquiv.toContinuousLinearMap)
  have hinj : Function.Injective (a.toLinearMap) := by
    intro u v he
    have h := (Q.q (f x)).symm.injective he
    have hi := InvariantTangentLine.left_derivative (T := f.toHomeomorph.toEquiv)
      f.holder.1 f.holder_symm.1 x
    apply (Q.q x).injective
    exact (hi _).symm.trans
      ((congrArg (mfderiv I(d) I(d) f.toHomeomorph.symm (f x)) h).trans (hi _))
  let : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  exact ContinuousLinearEquiv.ofBijective a (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj))

theorem action_apply (x : M) (w : W) :
    Q.q (f x) (Q.action f x w) = mfderiv I(d) I(d) f x (Q.q x w) :=
  (Q.q (f x)).apply_symm_apply _

/-- The same derivative data meet the orbit compatibility condition. -/
def derivativeOrbit (x : M) : DerivativeOrbit d f x (fun i => Q.action f (f^[i] x)) :=
  DerivativeOrbit.of_isometry (fun i => Q.q (f^[i] x)) (fun i w => by
    have h := Q.action_apply f (f^[i] x) w
    rw [Function.iterate_succ_apply']
    exact h.symm)

theorem smooth_columns (hf : ContMDiff I(d) I(d) 2 f) (w : W) :
    ContMDiff I(d) 𝓘(ℝ, W) 1 (fun x => Q.action f x w) :=
  Q.inverse_smooth.comp ((hf.contMDiff_tangentMap (m := 1) (by norm_num)).comp
    (Q.section_smooth w))

variable [CompactSpace M] [IsContMDiffRiemannianBundle I(d) ∞ V(d) TX(d,M)]
    [IsRiemannianManifold I(d) M]

theorem exists_lipschitz (hf : ContMDiff I(d) I(d) 2 f) (b : H ≃L[ℝ] W) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y w, ‖w‖ = 1 → ‖Q.action f y w - Q.action f x w‖ ≤ L * dist x y := by
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ V(d) TX(d,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle V(d) TX(d,M) := ⟨g, hg.continuous, hg'⟩
  exact three_columns b _ (fun w => lipschitz_normed (Q.smooth_columns f hf w))

end SmoothFrame

end

end LedrappierYoung.StrongArc
