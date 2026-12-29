import PesinBridge.Leaves
import RenormalisationCLT.Pesin.Unstable.LeafParamHolder
import RenormalisationCLT.Pesin.Regularity.TemperedUnstableHolder

/-! # Immersion of a fast set at a strict intermediate cutoff

The regularity estimate permits the Hölder constants of the nonlinear
terms to grow along the backward orbit. The graph estimates are derived
from these bounds.
-/

open Set Filter Metric Manifold
open scoped ContDiff Manifold
open RenormalisationCLT.PesinCore RenormalisationCLT.PesinCore.DominatedSystem
open RenormalisationCLT.PesinUnstable

namespace SmoothDynamics.Pesin

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S] [FiniteDimensional ℝ U]
  {sys : DominatedSystem U S} {r₀ r : sys.Rate}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {β : ℝ} {F : RenormalisationCLT.Pesin.C1PlusHolderDiffeo I M β}
  {Φ : ℤ → U × S → M} {ρ : ℕ → ℝ} {τ : ℝ}

set_option maxHeartbeats 800000 in
/-- The fast set is the range of an injective C¹⁺β immersion. The
assumptions on the affine charts and their dynamics are orbitwise. -/
theorem FastCharts.immersion
    (C : FastCharts r₀ r F.toHomeomorph.toEquiv Φ ρ τ)
    (hC : ∀ n, ContDiff ℝ 1 (sys.h n)) (hθ : sys.theta < 1)
    {A : ℤ → ℝ} {g : ℝ} (hA : ∀ n, 0 ≤ A n) (hg : 0 ≤ g)
    (hstep : ∀ n, A (n - 1) ≤ g * A n)
    (hD : ∀ n p q, ‖fderiv ℝ (sys.h n) p - fderiv ℝ (sys.h n) q‖ ≤ A n * ‖p - q‖ ^ β)
    (hb : g * sys.theta < sys.lam ^ β)
    (hΦ : ∀ k : ℕ, ∃ (c x : M) (L : (U × S) ≃L[ℝ] E),
      Φ (-(k : ℤ)) = Charts.affineChart I c x L ∧
      ball 0 (ρ k) ⊆ (Charts.affineChart I c x L).source) :
    let P := leafParamOnRadii r F.toHomeomorph.toEquiv Φ ρ
    P 0 = Φ 0 0 ∧ range P = FastLeaves.leaf F.toHomeomorph.toEquiv τ (Φ 0 0) ∧
      Function.Injective P ∧ RenormalisationCLT.Pesin.IsC1PlusHolder 𝓘(ℝ, U) I β P ∧
      ∀ u, Function.Injective (mfderiv 𝓘(ℝ, U) I P u) := by
  have hd : ∀ n, Differentiable ℝ (sys.h n) := fun n => (hC n).differentiable one_ne_zero
  have hF (n : ℤ) (p : U × S) : Charts.LocHolderAt (fderiv ℝ (sys.F n)) β p := by
    refine ⟨A n, hA n, univ, univ_mem, fun a _ b _ => ?_⟩
    rw [(hasFDerivAt_F (sys := sys) (hd n a)).fderiv,
      (hasFDerivAt_F (sys := sys) (hd n b)).fderiv, add_sub_add_left_eq_sub]
    exact hD n a b
  have hG (n : ℤ) (u : U) : Charts.LocHolderAt (fderiv ℝ (graphMap r n)) β u := by
    refine ⟨2 * g / (sys.lam * (sys.lam ^ β - g * sys.theta)) * A n,
      ?_, univ, univ_mem, fun v _ w _ => ?_⟩
    · have hp : 0 < sys.lam := r.pos
      have hgap := sub_pos.mpr hb
      exact mul_nonneg (by positivity) (hA n)
    · exact holder_fderiv_graphMap_of_tempered r hd hθ hA F.β_pos.le hg hstep hD hb n v w
  have hi (k : ℕ) : InjOn (Φ (-(k : ℤ))) (ball 0 (ρ k)) := by
    obtain ⟨c, x, L, he, hsrc⟩ := hΦ k
    rw [he]
    exact (Charts.affineChart I c x L).injOn.mono hsrc
  exact ⟨leafParamOnRadii_zero C.slow C.realizes C.tempered.le C.radius,
    C.range_eq_leaf, leafParamOnRadii_injective C.slow C.realizes C.tempered C.radius hi,
    leafParamOnRadii_isC1PlusHolder r hC hθ F hF hG C.slow C.realizes C.tempered C.radius hΦ,
    (leafParamOnRadii_contMDiff_immersion r hC hθ F.toDiffeomorph C.slow C.realizes
      C.tempered C.radius hΦ).2⟩

end SmoothDynamics.Pesin
