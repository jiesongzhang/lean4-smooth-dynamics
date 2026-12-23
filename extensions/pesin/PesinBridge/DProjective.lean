module

public import PesinBridge.DProjectiveRates
public import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Projective derivative spectrum in the quotient norm

Evaluate a tangent vector to the projective space at the chosen unit
center vector. Its value belongs to the quotient by the center line.
The norm of this class computes the norm of that tangent vector in
the model Hom(center, ambient / center). We compare it to the moving
slope norm under subexponential frame distortion.
-/

@[expose] public section

open Filter SmoothDynamics.GrowthTransport
open InvariantGraphs.ExampleVertical InvariantGraphs.ExampleProjective

namespace InvariantGraphs.CenterProjective

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : ℕ → W ≃L[ℝ] W} {e : ℕ → H ≃L[ℝ] W} {d : ℕ → Fin 3 → ℝ}
    {s c a : ℝ}

def centerSpace (u : H ≃L[ℝ] W) : Submodule ℝ W :=
  Submodule.span ℝ {u (axis 1)}

/-- The infinitesimal lift of a slope variation, modulo the center direction. -/
def tangentClass (u : H ≃L[ℝ] W) (v : V) : W ⧸ centerSpace u :=
  Submodule.Quotient.mk (u (v,0))

private theorem coords_of_tangentClass {u : H ≃L[ℝ] W} {v : V} {w : W}
    (h : Submodule.Quotient.mk w = tangentClass u v) : (u.symm w).1 = v := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    ((Submodule.Quotient.eq (centerSpace u)).mp h)
  rw [sub_eq_iff_eq_add.mp hr.symm, map_add, map_smul,
    u.symm_apply_apply, u.symm_apply_apply]
  simp [axis]

theorem tangentClass_bijective (u : H ≃L[ℝ] W) : Function.Bijective (tangentClass u) := by
  constructor
  · intro v w h
    simpa using (coords_of_tangentClass (u := u) (w := u (v,0)) (v := w) h)
  · intro x
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (centerSpace u) x
    refine ⟨(u.symm w).1, Eq.symm ((Submodule.Quotient.eq _).mpr ?_)⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨(u.symm w).2, ?_⟩
    apply u.symm.injective
    rw [map_smul, map_sub, u.symm_apply_apply, u.symm_apply_apply]
    ext <;> simp [axis]

theorem tangentClass_upper (u : H ≃L[ℝ] W) (v : V) {K : ℝ}
    (hK : ‖u.toContinuousLinearMap‖ ≤ K) : ‖tangentClass u v‖ ≤ K * ‖v‖ := by
  refine (Submodule.Quotient.norm_mk_le (centerSpace u) _).trans
    ((u.toContinuousLinearMap.le_opNorm (v,0)).trans ?_)
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]
  exact mul_le_mul_of_nonneg_right hK (norm_nonneg v)

theorem tangentClass_lower (u : H ≃L[ℝ] W) (v : V) {K : ℝ} (hp : 0 < K)
    (hK : ‖u.symm.toContinuousLinearMap‖ ≤ K) : ‖v‖ / K ≤ ‖tangentClass u v‖ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨w, hw, hl⟩ := Submodule.Quotient.norm_mk_lt (tangentClass u v) hε
  refine le_trans ((div_le_iff₀' hp).mpr ?_) hl.le
  calc
    ‖v‖ = ‖(u.symm w).1‖ := congrArg norm (coords_of_tangentClass hw).symm
    _ ≤ ‖u.symm w‖ := by rw [Prod.norm_def (u.symm w)]; exact le_max_left _ _
    _ ≤ K * ‖w‖ := (u.symm.toContinuousLinearMap.le_opNorm w).trans
      (mul_le_mul_of_nonneg_right hK (norm_nonneg _))

theorem rate_of_sandwich {v z K : ℕ → ℝ} (hz : HasRate z a) (hK : HasRate K 0)
    (h₁ : ∀ᶠ n in atTop, z n / K n ≤ v n)
    (h₂ : ∀ᶠ n in atTop, v n ≤ K n * z n) : HasRate v a := by
  have hlo := hz.div hK
  have hhi := hK.mul hz
  rw [sub_zero] at hlo
  rw [zero_add] at hhi
  have hp : ∀ᶠ n in atTop, 0 < v n := (hlo.1.and h₁).mono fun _ hn =>
    lt_of_lt_of_le hn.1 hn.2
  refine ⟨hp, tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo.2 hhi.2 ?_ ?_⟩
  · filter_upwards [hlo.1,h₁] with n hpos hn
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hn) (by positivity)
  · filter_upwards [hp,h₂] with n hpos hn
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hn) (by positivity)

/-- This is automatic for uniformly bounded frames and inverse frames. -/
def Tempered (e : ℕ → H ≃L[ℝ] W) : Prop :=
  ∃ K : ℕ → ℝ, HasRate K 0 ∧
    ∀ n, ‖(e n).toContinuousLinearMap‖ ≤ K n ∧ ‖(e n).symm.toContinuousLinearMap‖ ≤ K n

theorem tempered_of_bounded {K : ℝ} (hK : 0 < K)
    (hb : ∀ n, ‖(e n).toContinuousLinearMap‖ ≤ K ∧ ‖(e n).symm.toContinuousLinearMap‖ ≤ K) :
    Tempered e :=
  ⟨fun _ => K, hasRate_const hK, hb⟩

/-- Growth of the projective derivative measured in the ambient quotient. -/
def quotientRates (A : ℕ → W ≃L[ℝ] W) (e : ℕ → H ≃L[ℝ] W) : Set ℝ :=
  spectrum fun w n => ‖tangentClass (e n) (fderiv ℝ (inChart A e n) 0 w)‖

theorem InvariantFrame.quotient_rates (h : InvariantFrame A e d)
    (hs : LineRate A e 0 s) (hc : LineRate A e 1 c) (hu : LineRate A e 2 a)
    (hsa : s < a) (ht : Tempered e) : quotientRates A e = {s-c, a-c} := by
  obtain ⟨K, hK, hb⟩ := ht
  apply spectrum_of_cases
  intro w hw
  refine rate_of_sandwich (h.vector_rate hs hc hu hsa w hw) hK ?_ ?_
  · filter_upwards [hK.1] with n hn
    exact tangentClass_lower _ _ hn (hb n).2
  · exact Eventually.of_forall fun n => tangentClass_upper _ _ (hb n).1

/-- A positive vertical exponent selected by Theorem C can only be the
unstable-minus-center difference, even if zero is also allowed. -/
theorem InvariantFrame.only_positive (h : InvariantFrame A e d)
    (hs : LineRate A e 0 s) (hc : LineRate A e 1 c) (hu : LineRate A e 2 a)
    (hsc : s < c) (hca : c < a) (ht : Tempered e) {γ : ℝ} (hγ : 0 < γ)
    (hmem : γ = 0 ∨ γ ∈ quotientRates A e) : γ = a-c := by
  rw [h.quotient_rates hs hc hu (hsc.trans hca) ht, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hmem
  exact (hmem.resolve_left hγ.ne').resolve_left (ne_of_gt ((sub_neg.mpr hsc).trans hγ))

end

end InvariantGraphs.CenterProjective
