module

public import Billiards.RestartAnalyticRay

/-!
# The outgoing end of every secant

Compactness gives the far endpoint on any ray through an interior point.
The sign of the normal component chooses that endpoint uniquely even
when the starting point on the extended section line is outside the body.
-/

@[expose] public section

noncomputable section
namespace Billiards.AnalyticObstruction

open Entropy Optics Filter
open scoped Classical InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {p v : E}

def Secant (O : Oval E) (p v : E) : Prop :=
  ∃ s : ℝ, p + s • v ∈ interior O.body

def OutEnd (O : Oval E) (p v : E) (t : ℝ) : Prop :=
  p + t • v ∈ frontier O.body ∧ 0 < ⟪v, O.normal (p+t • v)⟫_ℝ

theorem exit_exists (hp : p ∈ interior O.body) (hv : ‖v‖ = 1) :
    ∃ t : ℝ, OutEnd O p v t := by
  let line := fun t : ℝ => p + t • v
  let K := Set.Ici (0:ℝ) ∩ line ⁻¹' O.body
  have hc : Continuous line := by unfold line; fun_prop
  have hk : IsClosed K := isClosed_Ici.inter (O.compact.isClosed.preimage hc)
  have ho : (0:ℝ) ∈ K := ⟨le_rfl, by simpa [line] using interior_subset hp⟩
  obtain ⟨C,hC⟩ := O.compact.bddAbove_image continuous_norm.continuousOn
  have sub : K ⊆ Set.Icc 0 (C+‖p‖) := by
    intro t ht
    have h₁ : ‖p + t • v‖ ≤ C := hC ⟨_, ht.2, rfl⟩
    have h₂ := norm_sub_le (p + t • v) p
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hv] at h₂
    exact ⟨ht.1, by linarith⟩
  have comp := isCompact_Icc.of_isClosed_subset hk sub
  obtain ⟨t,ht,high⟩ := comp.exists_isMaxOn ⟨0,ho⟩ continuous_id.continuousOn
  have hw : p + t • v ∈ frontier O.body := by
    refine ⟨subset_closure ht.2, ?_⟩
    intro hi
    have h : ∀ᶠ r in 𝓝[>] t, line r ∈ interior O.body :=
      (hc.continuousAt.eventually (isOpen_interior.mem_nhds hi)).filter_mono nhdsWithin_le_nhds
    obtain ⟨r,hr,htr⟩ := (h.and eventually_mem_nhdsWithin).exists
    have e : t < r := htr
    exact e.not_ge (high (show r ∈ K from ⟨le_trans ht.1 e.le, (show line r ∈ O.body from interior_subset hr)⟩))
  have h := O.strict_support hw hp
  rw [show p - (p+t • v) = -(t • v) by abel, inner_neg_left, real_inner_smul_left] at h
  refine ⟨t, hw, ?_⟩
  by_contra! he
  linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t from ht.1) he]

theorem Secant.outEnd (h : Secant O p v) (hv : ‖v‖ = 1) :
    ∃ t : ℝ, OutEnd O p v t := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := exit_exists hs hv
  refine ⟨s+t, ?_⟩
  unfold OutEnd
  rw [add_smul, ← add_assoc]
  exact ht

def displacement (O : Oval E) (p v : E) : ℝ :=
  if h : ∃ t, OutEnd O p v t then h.choose else 0

theorem selected (h : Secant O p v) (hv : ‖v‖ = 1) :
    OutEnd O p v (displacement O p v) := by
  rw [displacement, dite_eq_left (h.outEnd hv)]
  exact (h.outEnd hv).choose_spec

theorem OutEnd.after {s t : ℝ} (h : OutEnd O p v t) (hi : p + s • v ∈ interior O.body) :
    s < t := by
  have he := O.strict_support h.1 hi
  rw [add_sub_add_left_eq_sub, ← sub_smul, real_inner_smul_left] at he
  by_contra! ht
  exact he.not_ge (mul_nonneg (sub_nonneg.mpr ht) h.2.le)

end Billiards.AnalyticObstruction
