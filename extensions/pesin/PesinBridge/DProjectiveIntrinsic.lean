module

public import PesinBridge.DProjective

/-!
# The projective spectrum determined by a single invariant line

The normalized quotient formula for the projective differential makes
no reference to a choice of stable or unstable directions. We identify
this formula with the derivative of the projective action in the slope
charts, retaining all ambient representatives modulo the center line.
-/

@[expose] public section

open SmoothDynamics.GrowthTransport
open InvariantGraphs.ExampleVertical InvariantGraphs.ExampleProjective

namespace InvariantGraphs.CenterProjective

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : ℕ → W ≃L[ℝ] W} {e : ℕ → H ≃L[ℝ] W} {d : ℕ → Fin 3 → ℝ}
    {s c a : ℝ}

/-- Only the original linear dynamics and the orbit of the center direction
are used in this definition. The numerator is the length after taking the
quotient by the new center line. -/
def centerRates (A : ℕ → W ≃L[ℝ] W) (u : ℕ → W) : Set ℝ :=
  {γ | ∃ w : W, w ∉ Submodule.span ℝ {u 0} ∧
    HasRate (fun n => ‖(Submodule.Quotient.mk (forward A n w) :
      W ⧸ Submodule.span ℝ {u n})‖ / ‖forward A n (u 0)‖) γ}

theorem tangentClass_mk (u : H ≃L[ℝ] W) (v : V) (r : ℝ) :
    tangentClass u v = Submodule.Quotient.mk (u (v,r)) := by
  apply Eq.symm
  apply (Submodule.Quotient.eq _).mpr
  apply Submodule.mem_span_singleton.mpr
  refine ⟨r, ?_⟩
  rw [← map_smul, ← map_sub]
  congr 1
  ext <;> simp [axis]

theorem outside_center (u : H ≃L[ℝ] W) (v : V) (r : ℝ) :
    u (v,r) ∉ centerSpace u ↔ v ≠ 0 := by
  rw [← Submodule.Quotient.mk_eq_zero, ← tangentClass_mk]
  have hz : tangentClass u 0 = 0 := by
    rw [tangentClass_mk u 0 0, show ((0 : V),(0 : ℝ)) = (0 : H) from rfl,
      map_zero, Submodule.Quotient.mk_zero]
  rw [← hz, (tangentClass_bijective u).injective.eq_iff]

theorem InvariantFrame.all_forward (h : InvariantFrame A e d) (n : ℕ) (v : V) (r : ℝ) :
    forward A n (e 0 (v,r)) = coeff d n 1 • e n (induced d n v,r) := by
  have hexp (w : V) : ((w,r) : H) = (w,(1 : ℝ)) + (r-1) • axis 1 := by
    ext <;> simp [axis]
  rw [hexp, hexp (induced d n v), map_add, map_smul, map_add, map_smul,
    h.vector_forward, h.axis_forward, map_add, map_smul, smul_add, smul_comm (r-1)]

/-- The image of the infinitesimal variation w is the class of its forward
image divided by the signed center multiplier. Changing its representative
by an arbitrary multiple of the center direction leaves the result unchanged. -/
theorem InvariantFrame.tangent_image (h : InvariantFrame A e d) (n : ℕ) (w : W) :
    tangentClass (e n) (fderiv ℝ (inChart A e n) 0 ((e 0).symm w).1) =
      (coeff d n 1)⁻¹ • Submodule.Quotient.mk (forward A n w) := by
  obtain ⟨⟨v,r⟩,rfl⟩ := (e 0).surjective w
  rw [(e 0).symm_apply_apply, h.derivative, h.all_forward,
    Submodule.Quotient.mk_smul, inv_smul_smul₀ (h.coeff_ne n 1)]
  exact tangentClass_mk _ _ _

theorem InvariantFrame.tangent_norm (h : InvariantFrame A e d) (n : ℕ) (w : W) :
    ‖tangentClass (e n) (fderiv ℝ (inChart A e n) 0 ((e 0).symm w).1)‖ =
      ‖(Submodule.Quotient.mk (forward A n w) : W ⧸ centerSpace (e n))‖ /
        ‖forward A n (e 0 (axis 1))‖ := by
  rw [h.tangent_image, norm_smul, norm_inv, Real.norm_eq_abs, h.coeff_norm, inv_mul_eq_div]

/-- Equivalence of the center-only quotient formula and the full spectrum
of the derivative in the slope charts. No temperedness is needed here. -/
theorem InvariantFrame.center_eq_quotient (h : InvariantFrame A e d) :
    centerRates A (fun n => e n (axis 1)) = quotientRates A e := by
  have hv (v : V) (r : ℝ) :
      (fun n => ‖(Submodule.Quotient.mk (forward A n (e 0 (v,r))) :
          W ⧸ centerSpace (e n))‖ / ‖forward A n (e 0 (axis 1))‖) =
      (fun n => ‖tangentClass (e n) (fderiv ℝ (inChart A e n) 0 v)‖) := by
    funext n
    rw [← h.tangent_norm, (e 0).symm_apply_apply]
  apply Set.Subset.antisymm
  · rintro γ ⟨w, hw, hγ⟩
    obtain ⟨⟨v,r⟩,rfl⟩ := (e 0).surjective w
    refine ⟨v, (outside_center _ _ _).mp hw, ?_⟩
    dsimp only
    rw [← hv v r]
    exact hγ
  · rintro γ ⟨v, hv₀, hγ⟩
    refine ⟨e 0 (v,0), (outside_center _ _ _).mpr hv₀, ?_⟩
    dsimp only at hγ
    rw [← hv v 0] at hγ
    exact hγ

theorem InvariantFrame.center_rates (h : InvariantFrame A e d)
    (hs : LineRate A e 0 s) (hc : LineRate A e 1 c) (hu : LineRate A e 2 a)
    (hsa : s < a) (ht : Tempered e) :
    centerRates A (fun n => e n (axis 1)) = {s-c,a-c} :=
  h.center_eq_quotient.trans (h.quotient_rates hs hc hu hsa ht)

theorem InvariantFrame.only_positive_center (h : InvariantFrame A e d)
    (hs : LineRate A e 0 s) (hc : LineRate A e 1 c) (hu : LineRate A e 2 a)
    (hsc : s < c) (hca : c < a) (ht : Tempered e) {γ : ℝ} (hγ : 0 < γ)
    (hmem : γ = 0 ∨ γ ∈ centerRates A (fun n => e n (axis 1))) : γ = a-c := by
  rw [h.center_eq_quotient] at hmem
  exact h.only_positive hs hc hu hsc hca ht hγ hmem

end

end InvariantGraphs.CenterProjective
