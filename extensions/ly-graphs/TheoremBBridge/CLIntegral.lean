import TheoremBBridge.CLFlow

/-!
# Unique integrability of the center line

A tangent curve of bounded speed satisfies the same two orbit bounds as
the fixed point graph. The speed may vanish or have either sign. In
particular, integration of the continuous field is unique even without
any transverse Lipschitz assumption on that field.
-/

open Filter Set
open scoped Topology

namespace LedrappierYoung.StrongArc.Cone.Center
noncomputable section

variable {r : Fin 3 → ℝ} {ρ δ γ K : ℝ} {F : Coeff ≃ₜ Coeff} {p : Coeff → Coeff}
    {g : ℝ → Coeff} {C : ℝ} {s t : ℝ} {I : Set ℝ}

private theorem weighted_velocity (hp : 0 < ρ) (hF : ContDiff ℝ 1 F)
    (h : ∀ x, ∃ c : ℝ, ρ*|c| ≤ 1 ∧ fderiv ℝ F x (p x) = c • p (F x))
    (hg : ∃ v : ℝ, |v| ≤ C ∧ HasDerivAt g (v • p (g t)) t) (n : ℕ) :
    ∃ v : ℝ, ρ^n*|v| ≤ C ∧
      HasDerivAt (fun a => F^[n] (g a)) (v • p (F^[n] (g t))) t := by
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    obtain ⟨v,hv,hd⟩ := ih
    obtain ⟨c,hc,he⟩ := h (F^[n] (g t))
    refine ⟨v*c,?_,?_⟩
    · rw [pow_succ,abs_mul,mul_mul_mul_comm]
      exact (mul_le_of_le_one_right (by positivity) hc).trans hv
    have h' := ((hF.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hd)
    rw [map_smul,he,smul_smul] at h'
    simp only [Function.iterate_succ_apply']
    exact h'

private theorem weighted_chord (hp : 0 < ρ) (hF : ContDiff ℝ 1 F)
    (hn : ∀ x, ‖p x‖ = 1)
    (h : ∀ x, ∃ c : ℝ, ρ*|c| ≤ 1 ∧ fderiv ℝ F x (p x) = c • p (F x))
    (hI : Convex ℝ I) (hs : s ∈ I) (ht : t ∈ I)
    (hg : ∀ a ∈ I, ∃ v : ℝ, |v| ≤ C ∧ HasDerivAt g (v • p (g a)) a)
    (n : ℕ) : ρ^n * ‖F^[n] (g t) - F^[n] (g s)‖ ≤ C * ‖t-s‖ := by
  let y (a : ℝ) := ρ^n • F^[n] (g a)
  have hh (a) (ha : a ∈ I) : DifferentiableAt ℝ y a ∧ ‖deriv y a‖ ≤ C := by
    obtain ⟨v,hv,hd⟩ := weighted_velocity hp hF h (hg a ha) n
    have h' : HasDerivAt y (ρ^n • (v • p (F^[n] (g a)))) a := hd.const_smul (ρ^n)
    refine ⟨h'.differentiableAt,?_⟩
    rw [h'.deriv,norm_smul,norm_smul,hn,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (pow_pos hp n)]
    exact hv
  have hb := hI.norm_image_sub_le_of_norm_deriv_le
    (fun a ha => (hh a ha).1) (fun a ha => (hh a ha).2) hs ht
  unfold y at hb
  rwa [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hp n)] at hb

variable (G : Gap r ρ δ K) (N : Narrow (fderiv ℝ F) r δ γ)
    (P : Line F.toEquiv (fderiv ℝ F) 1 p)
    (hF : ContDiff ℝ 1 F) (hi : ContDiff ℝ 1 F.symm)
include G N P hF hi

theorem tracks_of_tangent (hI : Convex ℝ I) (hs : s ∈ I) (ht : t ∈ I)
    (hg : ∀ a ∈ I, ∃ v : ℝ, |v| ≤ C ∧ HasDerivAt g (v • p (g a)) a) :
    Tracks F ρ (g s) (g t) := by
  let c (x : Coeff) := fderiv ℝ F x (p x) 1
  have he (x : Coeff) : fderiv ℝ F x (p x) = c x • p (F x) := P.eq _
  have hc (x : Coeff) : abs (1 - |c x|) ≤ δ := by
    have h := abs_delta (N.pivot P x)
    rw [G.center] at h
    exact h
  refine tracks_of_both (weighted_chord G.rate hF P.norm ?_ hI hs ht hg)
    (weighted_chord G.rate hi P.norm ?_ hI hs ht hg)
  · intro x
    refine ⟨c x,?_,he _⟩
    have hu : |c x| ≤ 1+δ := by linarith [(abs_le.mp (hc x)).1]
    exact (mul_le_mul_of_nonneg_left hu G.rate.le).trans
      (by nlinarith [G.mid,G.small,G.error,G.shrink])
  intro x
  obtain ⟨y,rfl⟩ := F.surjective x
  have hl : ρ ≤ |c y| := by linarith [(abs_le.mp (hc y)).2,G.mid,G.small]
  have hp := G.rate.trans_le hl
  refine ⟨(c y)⁻¹,?_,?_⟩
  · rw [abs_inv,← div_eq_mul_inv]
    exact (div_le_one hp).mpr hl
  have hn : fderiv ℝ F.symm (F y) (fderiv ℝ F y (p y)) = p y := by
    rw [← ContinuousLinearMap.comp_apply,← fderiv_comp y
      (hi.differentiable one_ne_zero _) (hF.differentiable one_ne_zero _),
      show (F.symm ∘ F) = id from funext F.symm_apply_apply,fderiv_id]
    rfl
  rw [he,map_smul] at hn
  rw [F.symm_apply_apply]
  exact (inv_smul_eq_iff₀ (abs_pos.mp hp)).mpr hn.symm |>.symm

variable (H : Chords F r δ)
include H

/-- Any bounded-speed curve in the center line lies in one center graph. -/
theorem graph_of_tangent (hI : Convex ℝ I) (hs : s ∈ I) (ht : t ∈ I)
    (hg : ∀ a ∈ I, ∃ v : ℝ, |v| ≤ C ∧ HasDerivAt g (v • p (g a)) a) :
    graph G H (g s) (g t 1 - g s 1) = g t :=
  graph_unique G H (tracks_of_tangent G N P hF hi hI hs ht hg)

/-- Uniqueness for the normalized, possibly only continuous vector field. -/
theorem graph_of_integral (hI : Convex ℝ I) (hs : s ∈ I) (ht : t ∈ I)
    (hg : ∀ a ∈ I, HasDerivAt g (p (g a)) a) :
    graph G H (g s) (t-s) = g t := by
  have h := graph_of_tangent G N P hF hi H (C := 1) hI hs ht
    (fun a ha => ⟨1,abs_one.le,by rw [one_smul]; exact hg a ha⟩)
  have he (a : ℝ) (ha : a ∈ I) : HasDerivAt (fun t => g t 1 - t) 0 a := by
    have hc : HasDerivAt (fun t => g t 1) (p (g a) 1) a :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt.comp_hasDerivAt
        a (hg a ha)
    rw [P.axis] at hc
    have hh := hc.sub (hasDerivAt_id' a)
    rw [sub_self] at hh
    exact hh
  have h₀ := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a ha => (he a ha).hasDerivWithinAt) (C := 0) (fun a ha => (norm_zero : ‖(0:ℝ)‖ = 0).le)
    hs ht
  rw [zero_mul] at h₀
  have h₁ := norm_eq_zero.mp (h₀.antisymm (norm_nonneg _))
  rwa [show t-s = g t 1 - g s 1 by linarith only [h₁]]

/-- A global C¹ tangent curve need not have globally bounded speed. -/
theorem graph_of_C1 (hg : ContDiff ℝ 1 g)
    (htan : ∀ a, ∃ v : ℝ, deriv g a = v • p (g a)) (s t : ℝ) :
    graph G H (g s) (g t 1 - g s 1) = g t := by
  obtain ⟨C,hC⟩ := (isCompact_uIcc (a := s) (b := t)).exists_bound_of_continuousOn
    (contDiff_one_iff_deriv.mp hg).2.continuousOn
  refine graph_of_tangent G N P hF hi H (C := C) (convex_uIcc s t)
    left_mem_uIcc right_mem_uIcc ?_
  intro a ha
  obtain ⟨v,hv⟩ := htan a
  have hb := hC a ha
  rw [hv,norm_smul,P.norm,mul_one,Real.norm_eq_abs] at hb
  exact ⟨v,hb,hv ▸ (hg.differentiable one_ne_zero a).hasDerivAt⟩

end
end LedrappierYoung.StrongArc.Cone.Center
