module

public import Billiards.RestartAnalyticSection

/-!
# Planar sections and supporting lines

A segment is specified by its containing affine line, an open window
and an interior condition. The line parametrization is required to span
the hyperplane, the planar hypothesis. The window need not be bounded
away from the boundary. No connectedness of the window is required.
-/

@[expose] public section

noncomputable section
namespace Billiards.AnalyticObstruction

open Entropy Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Segment (O : Oval E) where
  S : Section E
  a : E
  b : E
  origin : S.onLine a
  orth : ⟪b, S.normal⟫_ℝ = 0
  nonzero : b ≠ 0
  full : ∀ q, ⟪q, S.normal⟫_ℝ = S.cut → ∃ x : ℝ, q = a + x • b
  inside : ∀ q, S.onLine q → q ∈ interior O.body

variable {O : Oval E} {v : E}

namespace Segment

variable (L : Segment O)

def coord (q : E) : ℝ := ⟪q-L.a, L.b⟫_ℝ / ‖L.b‖^2

theorem continuous_coord : Continuous L.coord := by
  unfold coord
  fun_prop

theorem point_coord (q : E) (hq : L.S.onLine q) : L.a + L.coord q • L.b = q := by
  obtain ⟨x, rfl⟩ := L.full q hq.1
  unfold coord
  rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr L.nonzero))]

theorem decompose (ht : L.S.transverse v) (q : E) :
    ∃ x t : ℝ, q = L.a + x • L.b + t • v := by
  let t := (⟪q,L.S.normal⟫_ℝ - L.S.cut) / ⟪v,L.S.normal⟫_ℝ
  have h : ⟪q-t • v, L.S.normal⟫_ℝ = L.S.cut := by
    unfold t
    rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ ht]
    ring
  obtain ⟨x, hx⟩ := L.full _ h
  exact ⟨x, t, by rw [← hx, sub_add_cancel]⟩

theorem perpendicular (hv : ‖v‖ = 1) (ht : L.S.transverse v) :
    ∃ e : E, e ≠ 0 ∧ ⟪v,e⟫_ℝ = 0 := by
  refine ⟨L.b-⟪v,L.b⟫_ℝ • v, ?_, ?_⟩
  · intro h
    have eq := sub_eq_zero.mp h
    have h' := congrArg (fun z => ⟪z,L.S.normal⟫_ℝ) eq
    dsimp only at h'
    rw [L.orth, real_inner_smul_left] at h'
    have hz := (mul_eq_zero.mp h'.symm).resolve_right ht
    exact L.nonzero (by rw [eq, hz, zero_smul])
  · rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
    ring

include L in
theorem approximate {p : E} (hp : p ∈ frontier O.body) :
    ∃ w : ℕ → E, (∀ n, w n ∈ interior O.body) ∧ Tendsto w atTop (𝓝 p) := by
  apply mem_closure_iff_seq_limit.mp
  rw [O.strict.convex.closure_interior_eq_closure_of_nonempty_interior
    ⟨L.a, L.inside _ L.origin⟩]
  exact hp.1

end Segment

theorem below_maximum {p q e : E} (he : e ≠ 0)
    (hmax : ∀ r ∈ O.body, ⟪r,e⟫_ℝ ≤ ⟪p,e⟫_ℝ) (hq : q ∈ interior O.body) :
    ⟪q,e⟫_ℝ < ⟪p,e⟫_ℝ := by
  have hc : ContinuousAt (fun t : ℝ => q+t • e) 0 := by fun_prop
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), q+t • e ∈ interior O.body :=
    (hc.eventually (isOpen_interior.mem_nhds (by simpa using hq))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, hpos⟩ := (h.and eventually_mem_nhdsWithin).exists
  have hh := hmax _ (interior_subset ht)
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hh
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (show 0 < t from hpos)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr he)))) hh

end Billiards.AnalyticObstruction
