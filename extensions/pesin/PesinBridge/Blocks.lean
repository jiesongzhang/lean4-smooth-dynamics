import PesinBridge.Discs

/-!
# Passing the actual linear step to the graph transform

This construction uses the original (unshifted) one-step maps, with no
rescaling of the nonlinear term. Only the fast factor needs finite dimension.
-/

open Filter Metric
open scoped NNReal
open RenormalisationCLT.PesinCore RenormalisationCLT.PesinCore.DominatedSystem

noncomputable section
namespace SmoothDynamics.Pesin

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ U]

/-- Recover an invertible fast block from the two invariant summands. -/
theorem system_of_blocks {a b : ℝ} (L : ℤ → (U × S) ≃L[ℝ] (U × S))
    (hu : ∀ i (u : U), (L i (u, 0)).2 = 0 ∧ Real.exp a * ‖u‖ ≤ ‖(L i (u, 0)).1‖)
    (hs : ∀ i (s : S), (L i (0, s)).1 = 0 ∧ ‖(L i (0, s)).2‖ ≤ Real.exp b * ‖s‖)
    (g : ℤ → U × S → U × S) {δ : ℝ≥0}
    (hδ : ∀ i, LipschitzWith δ (g i)) (h₀ : ∀ i, g i 0 = 0) :
    ∃ T : DominatedSystem U S, T.a = a ∧ T.b = b ∧ T.δ = δ ∧ T.h = g ∧
      ∀ i p, T.F i p = L i p + g i p := by
  let f (i : ℤ) := (ContinuousLinearMap.fst ℝ U S).comp
    ((L i).toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ U S))
  let h (i : ℤ) := (ContinuousLinearMap.snd ℝ U S).comp
    ((L i).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ U S))
  have inj (i : ℤ) : Function.Injective (f i) := by
    intro x y he
    have e : L i (x, 0) = L i (y, 0) :=
      Prod.ext he ((hu i x).1.trans (hu i y).1.symm)
    exact congrArg Prod.fst ((L i).injective e)
  let A (i : ℤ) := (LinearEquiv.ofBijective (f i).toLinearMap
    ⟨inj i, LinearMap.injective_iff_surjective.mp (inj i)⟩).toContinuousLinearEquiv
  have inv (i : ℤ) : ‖(A i).symm.toContinuousLinearMap‖ ≤ Real.exp (-a) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
    intro x
    have hx : Real.exp a * ‖(A i).symm x‖ ≤ ‖(A i) ((A i).symm x)‖ :=
      (hu i _).2
    rw [ContinuousLinearEquiv.apply_symm_apply] at hx
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]
    exact hx
  let T : DominatedSystem U S := ⟨A, h, g, a, b, δ, inv,
    fun i => ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le (fun s => (hs i s).2),
    hδ, h₀⟩
  refine ⟨T, rfl, rfl, rfl, rfl, ?_⟩
  rintro i ⟨x, y⟩
  have decomp : L i (x, y) = (A i x, h i y) := by
    have e : L i (x, 0) + L i (0, y) = L i (x, y) := by rw [← map_add]; simp
    rw [← e]
    apply Prod.ext
    · rw [Prod.fst_add, (hs i y).1, add_zero]; rfl
    · rw [Prod.snd_add, (hu i x).1, zero_add]; rfl
  rw [decomp]
  rfl

variable [CompleteSpace U] [CompleteSpace S]

/-- For sufficiently small errors every local fast disc in these coordinates
is a graph tangent to the fast summand. The two linear rates may be positive. -/
theorem discs_of_blocks {a b τ : ℝ} (hb : b < τ) (ha : τ < a) (ht : 0 ≤ τ)
    (L : ℤ → (U × S) ≃L[ℝ] (U × S))
    (hu : ∀ i (u : U), (L i (u, 0)).2 = 0 ∧ Real.exp a * ‖u‖ ≤ ‖(L i (u, 0)).1‖)
    (hs : ∀ i (s : S), (L i (0, s)).1 = 0 ∧ ‖(L i (0, s)).2‖ ≤ Real.exp b * ‖s‖) :
    ∃ d : ℝ, 0 < d ∧ ∀ {δ : ℝ≥0}, (δ : ℝ) < d →
      ∀ (f g : ℤ → U × S → U × S) (ρ H β : ℝ), 0 ≤ H → 0 < β →
      (∀ i, LipschitzWith δ (g i)) → (∀ i, g i 0 = 0) → (∀ i, ContDiff ℝ 1 (g i)) →
      (∀ i, fderiv ℝ (g i) 0 = 0) →
      (∀ i p q, ‖fderiv ℝ (g i) p - fderiv ℝ (g i) q‖ ≤ H * ‖p - q‖ ^ β) →
      (∀ i p, ‖p‖ ≤ ρ → f i p = L i p + g i p) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ℤ, ∃ ψ : U → S,
        fastDisc f ρ τ i = (fun u => (u, ψ u)) '' closedBall 0 ρ ∧
        ψ 0 = 0 ∧ fderiv ℝ ψ 0 = 0 ∧ LipschitzWith 1 ψ ∧ ContDiff ℝ 1 ψ ∧
        ∀ u v, ‖fderiv ℝ ψ u - fderiv ℝ ψ v‖ ≤ K * ‖u - v‖ ^ β := by
  obtain ⟨d, hd, h⟩ := exists_margin (U := U) (S := S) (b := b) (τ := τ) (a := a)
    (by simpa using hb) (by simpa using ha) (le_refl 0)
  refine ⟨d, hd, ?_⟩
  intro δ hδ f g ρ H β hH hβ hl h₀ hc hz hh hf
  obtain ⟨T, hTa, hTb, hTδ, rfl, hT⟩ := system_of_blocks L hu hs g hl h₀
  obtain ⟨r, s, hr, hs', hθ⟩ := h T hTa hTb (by rwa [hTδ])
  exact fastDisc_regular r s (by simpa using hr) (by simpa using hs') ht hθ hc hz hH hβ hh
    f (fun i p hp => (hf i p hp).trans (hT i p).symm)

end SmoothDynamics.Pesin
