import TheoremBBridge.VerticalInverse
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Local change of parameter for center arcs

The velocity in height coordinates is v divided by its height. The
transformed second derivative is continuous as a function of the
original two derivatives at every transverse velocity.
-/

open Filter Set Metric
open scoped Topology ContDiff

namespace LedrappierYoung.Vertical

noncomputable section

namespace HeightParameter

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {z : V →L[ℝ] ℝ} {γ : ℝ → V} {g : ℝ → ℝ} {s r R k : ℝ}


def velocity (z : V →L[ℝ] ℝ) (v : V) := (z v)⁻¹ • v

def acceleration (z : V →L[ℝ] ℝ) (v w : V) : V :=
  fderiv ℝ (velocity z) v ((z v)⁻¹ • w)

theorem smooth_velocity {v : V} (hv : z v ≠ 0) :
    ContDiffAt ℝ 1 (velocity z) v :=
  (z.contDiff.contDiffAt.inv hv).smul contDiffAt_id

theorem continuous_acceleration {v w : V} (hv : z v ≠ 0) :
    ContinuousAt (fun q : V × V => acceleration z q.1 q.2) (v,w) := by
  have hd := (smooth_velocity hv).continuousAt_fderiv one_ne_zero
  have hu : ContinuousAt (⇑z ∘ Prod.fst) (v,w) := z.continuous.continuousAt.comp continuousAt_fst
  exact (hd.comp continuousAt_fst).clm_apply ((hu.inv₀ hv).smul continuousAt_snd)

theorem inverse_smooth {u : ℝ → ℝ} {w : ℝ}
    (hu : ContDiffAt ℝ 2 u (g s)) (hd : HasDerivAt u w (g s)) (hw : w ≠ 0)
    (hc : ContinuousAt g s) (he : ∀ᶠ a in 𝓝 s, u (g a) = a) :
    ContDiffAt ℝ 2 g s := by
  have h := hd.hasFDerivAt_equiv hw
  have hn : (2 : ℕ∞ω) ≠ 0 := by decide
  have h₁ := hu.to_localInverse h hn
  rw [he.self_of_nhds] at h₁
  apply h₁.congr_of_eventuallyEq
  have h₂ := hc.eventually (hu.hasStrictFDerivAt h hn).eventually_left_inverse
  filter_upwards [he,h₂] with t ht ht'
  rw [ht] at ht'
  exact ht'.symm

theorem smooth_extension (hr : 0 < r) (hR : r < R)
    (h : ∀ t ∈ Ioo (-R) R, ContDiffAt ℝ 2 γ t) :
    ∃ δ : ℝ → V, ContDiff ℝ 2 δ ∧ EqOn δ γ (Ioo (-r) r) := by
  let b : ContDiffBump (0:ℝ) := ⟨r,R,hr,hR⟩
  let c (t : ℝ) := b t * t
  have hc : ContDiff ℝ 2 c := b.contDiff.mul contDiff_id
  have hi (t : ℝ) : c t ∈ Ioo (-R) R := by
    apply abs_lt.mp
    unfold c
    rcases lt_or_ge |t| R with ht | ht
    · rw [abs_mul,abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg t) b.le_one).trans_lt ht
    · have he : b t = 0 := b.zero_of_le_dist (by rwa [Real.dist_eq,sub_zero])
      rw [he,zero_mul,abs_zero]
      exact hr.trans hR
  refine ⟨γ ∘ c,contDiff_iff_contDiffAt.mpr
    (fun t => (h _ (hi t)).comp t hc.contDiffAt),?_⟩
  intro t ht
  have he : b t = 1 := b.one_of_mem_closedBall (by
    rw [mem_closedBall,Real.dist_eq,sub_zero]
    exact (abs_lt.mpr ht).le)
  simp [c,he]

theorem acceleration_eq {δ : ℝ → V}
    (he : δ =ᶠ[𝓝 s] γ ∘ g)
    (h : ∀ᶠ a in 𝓝 s, ContDiffAt ℝ 2 γ (g a) ∧ z (deriv γ (g a)) ≠ 0 ∧
      HasDerivAt g (z (deriv γ (g a)))⁻¹ a) :
    deriv (deriv δ) s = acceleration z (deriv γ (g s)) (deriv (deriv γ) (g s)) := by
  have h₁ : deriv δ =ᶠ[𝓝 s] velocity z ∘ deriv γ ∘ g := by
    filter_upwards [he.eventuallyEq_nhds,h] with a ha h'
    have hd := (h'.1.differentiableAt (by decide)).hasDerivAt
    exact ((hd.scomp a h'.2.2).congr_of_eventuallyEq ha).deriv
  obtain ⟨hγ,hz,hg⟩ := h.self_of_nhds
  have hd := ((hγ.derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero).hasDerivAt
  have hv := ((smooth_velocity hz).differentiableAt one_ne_zero).hasFDerivAt
  exact ((hv.comp_hasDerivAt s (hd.scomp s hg)).congr_of_eventuallyEq h₁).deriv

end HeightParameter
end
end LedrappierYoung.Vertical
