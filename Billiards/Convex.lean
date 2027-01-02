module

public import Billiards.Body

/-!
# Strict convexity and the boundary of the support body

All open chords of the parametrized curve lie in the interior. The proof
also characterizes the topological boundary without an appeal to a planar
separation theorem.
-/

@[expose] public section
noncomputable section
namespace Billiards.Support
open Real Set Filter
open scoped Topology

variable {H : ℝ → ℝ} {p : ℝ × ℝ}

theorem strict_of_interior (hp : p ∈ interior (body H)) (s : ℝ) : dot s p < H s := by
  let f (t : ℝ) : ℝ × ℝ := (p.1 + t * cos s,p.2 + t * sin s)
  have hc : Continuous f := by unfold f; fun_prop
  have hb : ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ body H :=
    hc.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp (by simpa [f] using hp))
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht'⟩ := (hpos.and
    (hb.filter_mono nhdsWithin_le_nhds)).exists
  have he : dot s (f t) = dot s p + t := by
    unfold dot f
    linear_combination t * Real.sin_sq_add_cos_sq s
  have hh := ht' s
  rw [he] at hh
  linarith

namespace Regular
variable (h : Regular H)
include h

theorem unique (hp : p ∈ body H) {s : ℝ} (he : dot s p = H s) : p = curve H s := by
  have hm : IsLocalMin (fun t ↦ H t - dot t p) s := by
    exact Eventually.of_forall fun t ↦ show H s - dot s p ≤ H t - dot t p by
      rw [he,sub_self]
      exact sub_nonneg.mpr (hp t)
  have hd := ((h.smooth.differentiable (by simp)) s).hasDerivAt
  have hh := hm.hasDerivAt_eq_zero (hd.sub (((Real.hasDerivAt_cos s).mul_const p.1).add
    ((Real.hasDerivAt_sin s).mul_const p.2)))
  unfold dot at he
  ext
  · change p.1 = X H s
    unfold X
    linear_combination cos s * he + sin s * hh - p.1 * Real.sin_sq_add_cos_sq s
  · change p.2 = Y H s
    unfold Y
    linear_combination sin s * he - cos s * hh - p.2 * Real.sin_sq_add_cos_sq s

theorem interior_eq : interior (body H) = inside H :=
  Subset.antisymm (fun _ hp ↦ strict_of_interior hp) (interior_maximal (inside_subset _) h.inside_open)

theorem frontier_eq : frontier (body H) = range (curve H) := by
  rw [frontier, (body_closed H).closure_eq, h.interior_eq]
  ext p
  constructor
  · rintro ⟨hp,hn⟩
    change ¬ ∀ s, dot s p < H s at hn
    push Not at hn
    obtain ⟨s,hs⟩ := hn
    exact ⟨s,(h.unique hp (le_antisymm (hp s) hs)).symm⟩
  · rintro ⟨s,rfl⟩
    exact ⟨h.curve_mem s,fun hi ↦ (hi s).ne (dot_curve H s)⟩

theorem strict : StrictConvex ℝ (body H) := by
  intro p hp q hq hne a b ha hb he
  rw [h.interior_eq]
  intro s
  have h₁ := hp s
  have h₂ := hq s
  have hd : dot s (a • p + b • q) = a * dot s p + b * dot s q := by
    simp only [dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [hd]
  have hr : a * H s + b * H s = H s := by rw [← add_mul,he,one_mul]
  refine lt_of_lt_of_eq ?_ hr
  rcases h₁.eq_or_lt with e|l
  · have hn : dot s q ≠ H s := fun f ↦ hne ((h.unique hp e).trans (h.unique hq f).symm)
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁ ha.le)
      (mul_lt_mul_of_pos_left (lt_of_le_of_ne h₂ hn) hb)
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left l ha)
      (mul_le_mul_of_nonneg_left h₂ hb.le)

theorem chord {s t : ℝ} (ha : s < t) (hb : t < s+2*π) :
    openSegment ℝ (curve H s) (curve H t) ⊆ interior (body H) :=
  h.strict.openSegment_subset (h.curve_mem _) (h.curve_mem _) (h.simple s t ha hb)

end Regular
end Billiards.Support
