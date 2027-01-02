module

public import Billiards.Support

/-!
# The convex body bounded by a support parametrization

The closed body is the intersection of supporting half-planes. We identify
the equality case by differentiating a nonnegative gap at its minimum.
-/

@[expose] public section
noncomputable section
namespace Billiards.Support
open Real Set
open scoped ContDiff Topology

def curve (H : ℝ → ℝ) (t : ℝ) : ℝ × ℝ := (X H t,Y H t)
def dot (s : ℝ) (p : ℝ × ℝ) : ℝ := cos s * p.1 + sin s * p.2
def body (H : ℝ → ℝ) := {p : ℝ × ℝ | ∀ s, dot s p ≤ H s}
def inside (H : ℝ → ℝ) := {p : ℝ × ℝ | ∀ s, dot s p < H s}

theorem dot_curve (H : ℝ → ℝ) (s : ℝ) : dot s (curve H s) = H s :=
  contact H s

theorem body_closed (H : ℝ → ℝ) : IsClosed (body H) := by
  simp only [body, ofPred_forall]
  exact isClosed_iInter fun s ↦ isClosed_le (by unfold dot; fun_prop) continuous_const

theorem inside_subset (H : ℝ → ℝ) : inside H ⊆ body H :=
  fun _ h s ↦ (h s).le

theorem body_convex (H : ℝ → ℝ) : Convex ℝ (body H) := by
  intro p hp q hq a b ha hb he s
  calc
    dot s (a • p + b • q) = a * dot s p + b * dot s q := by
      simp only [dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    _ ≤ a * H s + b * H s := add_le_add (mul_le_mul_of_nonneg_left (hp s) ha)
      (mul_le_mul_of_nonneg_left (hq s) hb)
    _ = H s := by rw [← add_mul,he,one_mul]

namespace Regular
variable {H : ℝ → ℝ} (h : Regular H)
include h

theorem curve_smooth : ContDiff ℝ ∞ (curve H) := by
  have hx : ContDiff ℝ ∞ (X H) :=
    (h.smooth.mul Real.contDiff_cos).sub (h.smooth_deriv.mul Real.contDiff_sin)
  have hy : ContDiff ℝ ∞ (Y H) :=
    (h.smooth.mul Real.contDiff_sin).add (h.smooth_deriv.mul Real.contDiff_cos)
  exact hx.prodMk hy

theorem curve_periodic : Function.Periodic (curve H) (2*π) := by
  intro t
  have he : deriv H (t+2*π) = deriv H t := by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f : ℝ → ℝ ↦ deriv f t) (funext h.periodic)
  simp only [curve,X,Y,he,h.periodic t,Real.sin_add_two_pi,Real.cos_add_two_pi]

theorem curve_mem (t : ℝ) : curve H t ∈ body H := by
  intro s
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t s
  rw [← (h.curve_periodic.zsmul n) t]
  rcases hn.1.eq_or_lt with he|he
  · rw [← he,dot_curve]
  · exact (h.strict_turn s _ he hn.2).le

theorem inside_open : IsOpen (inside H) := by
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  let n := {z : ℝ × (ℝ × ℝ) | dot z.1 z.2 < H z.1}
  have hn : IsOpen n := isOpen_lt (by unfold dot; fun_prop) (h.smooth.continuous.comp continuous_fst)
  have hs : Icc 0 (2*π) ×ˢ {p} ⊆ n := by
    rintro ⟨s,q⟩ ⟨_,hq⟩
    change q = p at hq
    subst q
    exact hp s
  obtain ⟨u,v,_,hv,hu,he,hsub⟩ := generalized_tube_lemma isCompact_Icc
    isCompact_singleton hn hs
  refine ⟨v,?_,hv,he (mem_singleton p)⟩
  intro q hq s
  obtain ⟨k,hk,_⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos s 0
  rw [zero_add] at hk
  have hq' : dot (s + k • (2*π)) q < H (s + k • (2*π)) :=
    hsub (show (s + k • (2*π), q) ∈ u ×ˢ v from ⟨hu (Ico_subset_Icc_self hk), hq⟩)
  have hd : Function.Periodic (fun t ↦ dot t q) (2*π) := by
    intro t
    simp only [dot,Real.cos_add_two_pi,Real.sin_add_two_pi]
  have hdd : dot (s + k • (2*π)) q = dot s q := hd.zsmul k s
  rwa [hdd,h.periodic.zsmul k s] at hq'

end Regular
end Billiards.Support
