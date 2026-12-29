import TheoremBBridge.SurfaceOrbit

/-!
# The strong direction lies in the center-unstable surface

We need only inverse containment and the arclength bound on the cover.
The reparametrization of each image may depend on the point and the step.
-/

open Filter Set
open scoped Topology

namespace LedrappierYoung.StrongArc.Cone.SheetOrbit

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : Coeff ≃ₜ Coeff} {ρ : ℝ} {x : Coeff} {G : ℝ × ℝ → Coeff}

variable (b : Coeff ≃L[ℝ] W) {T : W → W} {a : W → ℝ → W}
    (hT : ∀ x, b (F.symm x) = T (b x))
    (hb : ∀ p s, ∃ t : ℝ, |t| ≤ |s| ∧ T (a p s) = a (T p) t)

include hT hb in
theorem back_parameter (v : Coeff) (s : ℝ) (n : ℕ) :
    ∃ t : ℝ, |t| ≤ |s| ∧
      b (F.symm^[n] (b.symm (a (b v) s))) = a (b (F.symm^[n] v)) t := by
  induction n with
  | zero => exact ⟨s, le_rfl, b.apply_symm_apply _⟩
  | succ n ih =>
    obtain ⟨u, hu, he⟩ := ih
    obtain ⟨t, ht, ht'⟩ := hb (b (F.symm^[n] v)) u
    refine ⟨t, ht.trans hu, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hT, hT, he, ht']

include hT hb in
theorem back_related (hρ : ρ ≤ 1) (hρ₀ : 0 ≤ ρ)
    (ha : ∀ p s, ‖a p s - p‖ ≤ |s|) (v : Coeff) (s : ℝ) :
    Related F ρ (b.symm (a (b v) s)) v := by
  refine ⟨‖b.symm.toContinuousLinearMap‖ * |s|, fun n => ?_⟩
  obtain ⟨t, ht, he⟩ := back_parameter b hT hb v s n
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hρ₀ hρ)).trans ?_
  let w := F.symm^[n] (b.symm (a (b v) s)) - F.symm^[n] v
  have h : ‖b w‖ ≤ |s| := by
    unfold w
    rw [map_sub, he]
    exact (ha _ t).trans ht
  change ‖w‖ ≤ _
  calc
    _ = ‖b.symm (b w)‖ := by rw [b.symm_apply_apply]
    _ ≤ ‖b.symm.toContinuousLinearMap‖ * ‖b w‖ :=
      b.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left h (norm_nonneg _)

include hT hb in
theorem Plane.strong (H : Plane F ρ x G) (hρ : ρ ≤ 1) (hρ₀ : 0 ≤ ρ)
    (ha : ∀ p s, ‖a p s - p‖ ≤ |s|)
    (hc : Continuous (fun q : W × ℝ => a q.1 q.2)) (h0 : ∀ p, a p 0 = p)
    {M : Type} (π : W → M) (arc : M → ℝ → M)
    (he : ∀ p s, arc (π p) s = π (a p s)) (S : Set (ℝ × ℝ)) (hS : S ∈ 𝓝 0) :
    ∀ᶠ q in 𝓝 (0 : (ℝ × ℝ) × ℝ), arc (π (b (G q.1))) q.2 ∈ (π ∘ b ∘ G) '' S := by
  let c (v : Coeff) (t : ℝ) := b.symm (a (b v) t)
  have hcc : Continuous (fun q : Coeff × ℝ => c q.1 q.2) :=
    b.symm.continuous.comp (hc.comp ((b.continuous.comp continuous_fst).prodMk continuous_snd))
  have hz : ∀ v, c v 0 = v := by simp [c, h0]
  filter_upwards [H.saturated hρ₀ hcc hz (back_related b hT hb hρ hρ₀ ha) S hS] with q hq
  obtain ⟨p, hp, hp'⟩ := hq
  exact ⟨p, hp, by simp only [Function.comp_apply, hp', c, b.apply_symm_apply, he]⟩

end
end LedrappierYoung.StrongArc.Cone.SheetOrbit
