import TheoremBBridge.CJContinuous
import TheoremBBridge.CJAlong
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# A continuous acceleration field along every integral curve

The first component of the triangular iteration is a sequence of
continuous sections converging uniformly to the given central section.
The second component converges in the same norm. Uniform convergence of
the directional derivatives identifies its limit as acceleration.
-/

open Filter Set
open scoped Topology ContDiff NNReal

namespace LedrappierYoung.StrongArc.Cone.CenterJet

noncomputable section

variable {X : Type} [MetricSpace X] [CompactSpace X]
    {f : X ≃ X} {r : Fin 3 → ℝ} {δ γ : ℝ}
    {D : X → Coeff →L[ℝ] Coeff} {J : X → Coeff → Coeff}
    {π : Coeff → X} {p : X → Coeff}

theorem twice (g q v : ℝ → Coeff) (hg : ∀ t, HasDerivAt g (q t) t)
    (hq : ∀ t, HasDerivAt q (v t) t) (hv : Continuous v) : ContDiff ℝ 2 g := by
  have h₁ : deriv g = q := funext fun t => (hg t).deriv
  have h₂ : deriv q = v := funext fun t => (hq t).deriv
  refine (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun t => (hg t).differentiableAt,fun e => (by cases e),?_⟩
  rw [h₁,contDiff_one_iff_deriv,h₂]
  exact ⟨fun t => (hq t).differentiableAt,hv⟩

theorem regular (hπ : Continuous π)
    (P : Line f D 1 p) (h : Narrow D r δ γ) (hc : r 1 = 1) (hδ : 5*δ < γ)
    (H : ContinuousData f D J (fun x => D x (p x) 1))
    (R : Rules π p f D J (fun x => D x (p x) 1)) :
    ∃ j : X → Coeff, Continuous j ∧ ∀ g : ℝ → Coeff,
      (∀ t, HasDerivAt g (p (π (g t))) t) →
      ContDiff ℝ 2 g ∧ ∀ t, HasDerivAt (fun s => p (π (g s))) (j (π (g t))) t := by
  obtain ⟨K,W⟩ := window h P hc hδ
  obtain ⟨u,hu,hb,he,ht⟩ := H.iterates h P
  let A : C(X,Coeff) → C(X,Coeff) → Prop := fun q v => Along π p q v
  have h₀ : A (u 0) 0 := by
    rw [hu]
    exact Along.const _ _ _
  have hs (n : ℕ) (v : C(X,Coeff)) (a : A (u n) v) :
      A (u (n+1)) (H.lift r (u n) v) := by
    unfold A
    rw [he]
    exact R.transform a hc
  obtain ⟨v,j,hv,hj⟩ := iterate ht
    (H.contraction h W (fun x => (P.norm x).le))
    (fun n => H.contraction h W (hb n)) H.continuous_lift hs h₀
  refine ⟨j,j.continuous,fun g hg => ?_⟩
  have hh (n t) : HasDerivAt (fun s => u n (π (g s))) (v n (π (g t))) t := by
    have d := hv n g t 1 (by rw [one_smul]; exact hg t)
    rwa [one_smul] at d
  have hp := along_limit ht hj (fun s => π (g s)) hh
  have hgc : Continuous g := continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)
  exact ⟨twice g _ _ hg hp (j.continuous.comp (hπ.comp hgc)),hp⟩

end
end LedrappierYoung.StrongArc.Cone.CenterJet
