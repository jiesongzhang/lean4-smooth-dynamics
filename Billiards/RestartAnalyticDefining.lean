module

public import Billiards.RestartAnalyticRay

/-!
# From a regular defining function to the outward conormal

A standard local description of an analytic oval uses signed analytic
defining functions with nonvanishing differential. We derive the
proportionality of the differential to the supporting unit normal. The
only geometric input is the strict support inequality for interior points.
-/

@[expose] public section

noncomputable section
namespace Billiards.AnalyticObstruction

open Entropy Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {p v : E} {G : E → ℝ} {D : E →L[ℝ] ℝ}

def AnalyticBoundary (O : Oval E) : Prop :=
  ∀ q ∈ frontier O.body, ∃ G : E → ℝ,
    ∀ᶠ p in 𝓝 q, AnalyticAt ℝ G p ∧ fderiv ℝ G p ≠ 0 ∧
      (G p = 0 ↔ p ∈ frontier O.body) ∧ (G p < 0 ↔ p ∈ interior O.body)

theorem negative_direction (he : G p = 0) (hg : HasFDerivAt G D p)
    (h : ∀ᶠ q in 𝓝 p, G q < 0 → q ∈ interior O.body)
    (hv : D v < 0) :
    ∃ t : ℝ, 0 < t ∧ p + t • v ∈ interior O.body := by
  have hl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have hd : HasDerivAt (fun t : ℝ => G (p+t • v)) (D v) 0 := by
    have hd' : HasFDerivAt G D (p+(0:ℝ) • v) := by simpa using hg
    exact hd'.comp_hasDerivAt 0 hl
  have hold : Tendsto (fun t : ℝ => p + t • v) (𝓝[>] 0) (𝓝 p) := by
    have hc := hl.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    simpa using hc
  have hlaw := hold.eventually h
  have hneg := hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hv)
  obtain ⟨t, ⟨ht, hn⟩, ht'⟩ := ((hlaw.and hneg).and eventually_mem_nhdsWithin).exists
  have ht₀ : 0 < t := ht'
  refine ⟨t, ht₀, ht ?_⟩
  change t⁻¹ • (G (p + (0+t) • v) - G (p + (0:ℝ) • v)) < 0 at hn
  rw [zero_add, zero_smul, add_zero, he, sub_zero, smul_eq_mul] at hn
  by_contra! hh
  exact hn.not_ge (mul_nonneg (inv_pos.mpr ht₀).le hh)

theorem defining_sign (hp : p ∈ frontier O.body) (he : G p = 0)
    (hg : HasFDerivAt G D p) (h : ∀ᶠ q in 𝓝 p, G q < 0 → q ∈ interior O.body)
    (hv : D v < 0) : ⟪v,O.normal p⟫_ℝ < 0 := by
  obtain ⟨t,ht,hi⟩ := negative_direction he hg h hv
  have hs := O.strict_support hp hi
  rw [add_sub_cancel_left, real_inner_smul_left] at hs
  by_contra! hge
  exact hs.not_ge (mul_nonneg ht.le hge)

theorem conormal (hp : p ∈ frontier O.body) (he : G p = 0)
    (hg : HasFDerivAt G D p) (h : ∀ᶠ q in 𝓝 p, G q < 0 → q ∈ interior O.body)
    (hne : D ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ D = c • innerSL ℝ (O.normal p) := by
  let n := O.normal p
  have hn : ⟪n,n⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖n‖ = 1 from O.unit _ hp, one_pow]
  have nonneg (w : E) (hw : 0 ≤ ⟪w,n⟫_ℝ) : 0 ≤ D w :=
    le_of_not_gt fun k => hw.not_gt (defining_sign hp he hg h k)
  have equality : D = (D n) • innerSL ℝ (O.normal p) := by
    ext w
    let y := w - ⟪w,n⟫_ℝ • n
    have h₁ : ⟪y,n⟫_ℝ = 0 := by
      unfold y
      rw [inner_sub_left, real_inner_smul_left, hn, mul_one, sub_self]
    have h₂ := nonneg y h₁.ge
    have h₃ := nonneg (-y) (by rw [inner_neg_left, h₁, neg_zero])
    rw [map_neg] at h₃
    have hy := le_antisymm (neg_nonneg.mp h₃) h₂
    unfold y at hy
    rw [map_sub, map_smul, smul_eq_mul] at hy
    change D w = D n * ⟪n,w⟫_ℝ
    rw [real_inner_comm, mul_comm]
    exact sub_eq_zero.mp hy
  refine ⟨D n, (nonneg n (by rw [hn]; norm_num)).lt_of_ne ?_, equality⟩
  intro hzero
  rw [← hzero, zero_smul] at equality
  exact hne equality

end Billiards.AnalyticObstruction
