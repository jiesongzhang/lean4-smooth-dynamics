import TheoremBBridge.CUCrossing

/-!
# Continuous global product coordinates

The point of intersection varies jointly continuously with the two
reference points. The only inputs are the two derivative estimates in
eigenbasis coordinates, one for each direction of time. The result is
on the universal cover.
-/

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.CU

noncomputable section

open Backward (diff)

variable {r : Fin 3 → ℝ} {ρ K σ a L : ℝ} {F G : Coeff ≃ₜ Coeff}
    (H : Bounds (diff F) ρ r K) (P : Backward.Bounds (diff G) σ a L)

private theorem continuous_fixed {X : Type} [MetricSpace X] {k : ℝ} (hk : k < 1)
    (φ : X → ℝ → ℝ) (hc : ∀ t, Continuous fun p => φ p t)
    (hl : ∀ p s t, |φ p s - φ p t| ≤ k * |s-t|)
    (f : X → ℝ) (hf : ∀ p, φ p (f p) = f p) : Continuous f := by
  rw [Metric.continuous_iff]
  intro p ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuous_iff.mp (hc (f p)) p ((1-k)*ε)
    (mul_pos (sub_pos.mpr hk) hε)
  refine ⟨δ,hδ,fun q hq => ?_⟩
  have hu := h q hq
  rw [Real.dist_eq,hf p] at hu
  have hv := hl q (f q) (f p)
  rw [hf q] at hv
  rw [Real.dist_eq]
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hk.le)
  linarith only [hu,hv,abs_sub_le (f q) (φ q (f p)) (f p)]

def transverseGraph (y : Coeff) (t : ℝ) : Coeff :=
  flip (Backward.graph P (flip y) (t - y 0))

theorem transverse_graph_cont :
    Continuous fun p : Coeff × ℝ => transverseGraph P p.1 p.2 := by
  have cf : Continuous flip := continuous_pi fun i => continuous_apply i.rev
  have hp : Continuous (fun p : Coeff × ℝ => (flip p.1,p.2 - p.1 0)) :=
    (cf.comp continuous_fst).prodMk (continuous_snd.sub ((continuous_apply 0).comp continuous_fst))
  have h := cf.comp ((Backward.graph_continuous P).comp hp)
  simp only [Function.comp_def] at h
  exact h

theorem transverse_graph_lip (y : Coeff) (s t : ℝ) :
    ‖transverseGraph P y s - transverseGraph P y t‖ ≤ |s-t| := by
  rw [transverseGraph,transverseGraph,flip_sub,flip_norm,Backward.graph_norm,
    sub_sub_sub_cancel_right]

set_option maxHeartbeats 320000 in
include H P in
theorem continuous_product (hG : ∀ x, G.symm (flip x) = flip (F x)) :
    ∃ I : Coeff × Coeff → Coeff, Continuous I ∧ ∀ x y z,
      z = I (x,y) ↔
        (∃ C : ℝ, ∀ n : ℕ, ρ^n * ‖F.symm^[n] z - F.symm^[n] x‖ ≤ C) ∧
        (∃ C : ℝ, ∀ n : ℕ, σ^n * ‖F^[n] z - F^[n] y‖ ≤ C) := by
  have he (p : Coeff × Coeff) := global_product H P hG p.1 p.2
  choose I hI using fun p => (he p).exists
  refine ⟨I,?_,fun x y z => ⟨fun hz => hz.symm ▸ hI (x,y),
    fun hz => (he (x,y)).unique hz (hI _)⟩⟩
  let b (p : Coeff × Coeff) := I p 0
  have hb (p : Coeff × Coeff) : transverseGraph P p.2 (b p) = I p := by
    obtain ⟨C,hC⟩ := (hI p).2
    have hw (n : ℕ) : σ^n * ‖G.symm^[n] (flip (I p)) - G.symm^[n] (flip p.2)‖ ≤ C := by
      rw [reverse_weight hG]
      exact hC n
    exact (congrArg flip (Backward.graph_unique P hw).symm).trans (flip_flip _)
  let φ (p : Coeff × Coeff) (t : ℝ) :=
    graph H p.1 (axes (transverseGraph P p.2 t) - axes p.1) 0
  have hc (t : ℝ) : Continuous fun p => φ p t := by
    have ht := (transverse_graph_cont P).comp
      ((continuous_snd : Continuous (Prod.snd : Coeff × Coeff → Coeff)).prodMk
        (continuous_const (y := t)))
    have h := (graph_continuous H).comp (continuous_fst.prodMk
      ((axes.continuous.comp ht).sub (axes.continuous.comp continuous_fst)))
    simp only [Function.comp_def] at h
    exact continuous_pi_iff.mp h 0
  have hl (p : Coeff × Coeff) (s t : ℝ) :
      |φ p s - φ p t| ≤ K * |s-t| := by
    unfold φ
    refine (slow_lipschitz H p.1 _ _).trans (mul_le_mul_of_nonneg_left ?_ H.pos)
    rw [sub_sub_sub_cancel_right,← map_sub]
    exact (axes_norm _).trans (transverse_graph_lip P _ _ _)
  have hp (p : Coeff × Coeff) : φ p (b p) = b p := by
    unfold φ
    rw [hb,← (label_iff_graph H p.1 (I p)).mp ((label_iff H _ _).mpr (hI p).1)]
  have h := (transverse_graph_cont P).comp
    (continuous_snd.prodMk (continuous_fixed H.small φ hc hl b hp))
  exact h.congr hb

theorem product_of_narrow {q : Fin 3 → ℝ} {δ γ δ' γ' : ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hr : ∀ x, G.symm (flip x) = flip (F x))
    (A : Narrow (fderiv ℝ F) r δ γ) (B : Narrow (fderiv ℝ G) q δ' γ')
    (hs : |r 0| < 1) (hc : |r 1| = 1) (hu : 1 < |r 2|)
    (hs' : |q 0| ≤ 1) (hc' : |q 1| = 1) :
    ∃ σ > (1:ℝ), ∃ I : Coeff × Coeff → Coeff, Continuous I ∧ ∀ x y z,
      z = I (x,y) ↔
        (∃ C : ℝ, ∀ n : ℕ, ((|r 0|+1)/2)^n * ‖F.symm^[n] z - F.symm^[n] x‖ ≤ C) ∧
        (∃ C : ℝ, ∀ n : ℕ, σ^n * ‖F^[n] z - F^[n] y‖ ≤ C) := by
  obtain ⟨_,H⟩ := bounds_of_narrow F hF A hs hc hu
  obtain ⟨σ,_,_,P⟩ := Backward.bounds_of_narrow G hG B hs' hc'
  exact ⟨σ,P.rate,continuous_product H P hr⟩

end
end LedrappierYoung.StrongArc.Cone.CU
