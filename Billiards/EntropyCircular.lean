module

public import Billiards.EntropyOval
public import Billiards.OpticsPath

/-!
# Supporting normals of the two circular arcs

The hypothesis prescribes the points of an open circular arc contained
in the boundary. We recover the radial normal by testing the supporting
inequality on a perturbation toward the supporting normal.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Optics Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ} {e : Axis E} {n N : E}

theorem cap_margin {A : Endpoint e} {B : Endpoint e.opp} {d : ℕ} {x : ℤ → E}
    (hd : d % 2 = 1) (hr : |ρ| ≤ 1/1024) (hx : Solves (A.segment B d) ρ x)
    (i : ℤ) : Real.sqrt 3 / 2 < ⟪(e.alt i).vec, x i⟫_ℝ := by
  obtain ⟨_, _, _, _, hl, hr'⟩ := hx.reflection hr i
  have hc : (87:ℝ)/100 ≤ ⟪(e.alt i).vec, x i⟫_ℝ := by
    by_cases h : i = 0
    · have h' : i ≠ (d:ℤ) := by omega
      rw [(A.next_shape B h').1, Axis.dir_diam] at hr'
      exact hr'
    · rw [(A.prev_shape B hd h).1, Axis.dir_diam] at hl
      exact hl
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem radial_eq_of_support (hn : ‖n‖ = 1) (hN : ‖N‖ = 1) (h : 0 ≤ ⟪n,N⟫_ℝ)
    {t : ℝ} (ht : 0 < t) (hs : ⟪dir (n + t • N),N⟫_ℝ ≤ ⟪n,N⟫_ℝ) : N = n := by
  have size : ‖n + t • N‖ ≤ 1 + t := by
    apply (norm_add_le _ _).trans
    rw [hn, norm_smul, hN, Real.norm_eq_abs, abs_of_pos ht, mul_one]
  have low : ⟪n,N⟫_ℝ + t ≤ (1+t) * ⟪n,N⟫_ℝ := by
    calc
      _ = ‖n + t • N‖ * ⟪dir (n + t • N),N⟫_ℝ := by
        rw [← real_inner_smul_left, rescale_dir, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hN]
        ring
      _ ≤ ‖n + t • N‖ * ⟪n,N⟫_ℝ := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right size h
  have one : 1 ≤ ⟪n,N⟫_ℝ := by
    apply le_of_mul_le_mul_left _ ht
    linarith
  have hn' := norm_sub_sq_real n N
  rw [hn, hN] at hn'
  have eq : ‖n-N‖ = 0 := by nlinarith [norm_nonneg (n-N)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp eq)).symm

namespace Oval

variable (O : Oval E)

/-- The cap arcs with centers at the opposite poles. -/
def Circular (e : Axis E) (ρ : ℝ) : Prop :=
  ∀ i : ℤ, ∀ u : E, ‖u‖ = 1 → Real.sqrt 3 / 2 < ⟪(e.alt i).vec,u⟫_ℝ →
    (e.alt i).vec + ρ • u ∈ frontier O.body

namespace Circular

variable {O} (arcs : O.Circular e ρ)
include arcs

theorem pole_mem (i : ℤ) : (1 + ρ) • (e.alt i).vec ∈ O.body := by
  have h : Real.sqrt 3 / 2 < ⟪(e.alt i).vec,(e.alt i).vec⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, (e.alt i).unit]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  rw [add_smul, one_smul]
  exact O.boundary_inside (arcs i _ (e.alt i).unit h)

theorem center_mem (hr : 0 < ρ) (i : ℤ) : (e.alt i).vec ∈ O.body := by
  have hm := arcs.pole_mem i
  have hn := arcs.pole_mem (i+1)
  rw [Axis.alt_next, Axis.opp_vec, smul_neg] at hn
  let t := ρ / (2 * (1+ρ))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := (div_lt_one (by positivity : 0 < 2 * (1+ρ))).mpr (by linarith)
  have h := O.strict.convex hm hn (sub_pos.mpr ht').le ht.le (by ring)
  have eq : (1-t) * (1+ρ) - t * (1+ρ) = 1 := by unfold t; field_simp; ring
  rw [smul_neg, smul_smul, smul_smul, ← sub_eq_add_neg, ← sub_smul, eq, one_smul] at h
  exact h

theorem radial (hr : 0 < ρ) (i : ℤ) (hn : ‖n‖ = 1)
    (hit : Real.sqrt 3 / 2 < ⟪(e.alt i).vec,n⟫_ℝ) :
    O.normal ((e.alt i).vec + ρ • n) = n := by
  let a := (e.alt i).vec
  let N := O.normal (a + ρ • n)
  have hp : a + ρ • n ∈ frontier O.body := arcs i n hn hit
  have hN : ‖N‖ = 1 := O.unit _ hp
  have sign : 0 ≤ ⟪n,N⟫_ℝ := by
    have h := O.support _ hp _ (arcs.center_mem hr i)
    change ⟪a - (a + ρ • n),N⟫_ℝ ≤ 0 at h
    rw [show a - (a + ρ • n) = -(ρ • n) by abel, inner_neg_left, real_inner_smul_left] at h
    nlinarith
  let u := fun t : ℝ => n + t • N
  have hu : ContinuousAt u 0 := by unfold u; fun_prop
  have hu0 : u 0 = n := by simp [u]
  have nonzero : ‖u 0‖ ≠ 0 := by rw [hu0, hn]; norm_num
  have hd : ContinuousAt (fun t => dir (u t)) 0 := (hu.norm.inv₀ nonzero).smul hu
  have inside : ∀ᶠ t in 𝓝 (0:ℝ), Real.sqrt 3 / 2 < ⟪a, dir (u t)⟫_ℝ := by
    have hc : ContinuousAt (fun t => ⟪a, dir (u t)⟫_ℝ) 0 := continuousAt_const.inner hd
    have h0 : Real.sqrt 3 / 2 < ⟪a, dir (u 0)⟫_ℝ := by
      rw [hu0, dir, hn, inv_one, one_smul]
      exact hit
    exact hc.eventually (lt_mem_nhds h0)
  have nz : ∀ᶠ t in 𝓝 (0:ℝ), 0 < ‖u t‖ :=
    hu.norm.eventually (lt_mem_nhds (by change 0 < ‖u 0‖; rw [hu0, hn]; norm_num))
  have both : ∀ᶠ t in 𝓝[>] (0:ℝ),
      Real.sqrt 3 / 2 < ⟪a, dir (u t)⟫_ℝ ∧ 0 < ‖u t‖ :=
    (inside.and nz).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨hcap, hpos⟩, ht⟩ := (both.and eventually_mem_nhdsWithin).exists
  have hm := arcs i (dir (u t)) (norm_dir hpos) hcap
  have hs := O.support _ hp _ (O.boundary_inside hm)
  change ⟪a + ρ • dir (u t) - (a + ρ • n),N⟫_ℝ ≤ 0 at hs
  rw [add_sub_add_left_eq_sub, ← smul_sub, real_inner_smul_left, inner_sub_left] at hs
  apply radial_eq_of_support hn hN sign (show 0 < t from ht)
  change ⟪dir (u t),N⟫_ℝ ≤ ⟪n,N⟫_ℝ
  nlinarith

end Circular
end Oval
end Billiards.Entropy
