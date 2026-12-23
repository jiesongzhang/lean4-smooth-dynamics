module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A local two-map estimate from a derivative bound on the kernel

On the compact set of unit vectors where the first derivative is too
large, the second derivative is bounded away from zero. This separation
survives the little-o errors at the common base point.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace InvariantGraphs

variable {E U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : E →L[ℝ] U} {H : E →L[ℝ] V} {r : ℝ}

/-- Directions on which `G` exceeds its kernel bound by a fixed slack
are uniformly separated from the kernel of `H`. -/
theorem windowLinear_separation (hr : 0 < r)
    (hker : ∀ v, H v = 0 → ‖G v‖ ≤ r * ‖v‖) :
    ∃ d : ℝ, 0 < d ∧ ∀ v, ‖G v‖ ≤ (r + r / 2) * ‖v‖ ∨ d * ‖v‖ ≤ ‖H v‖ := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let S := sphere (0 : E) 1 ∩ {w | r + r / 2 ≤ ‖G w‖}
  have hc : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_le continuous_const G.continuous.norm)
  have hd : ∃ d : ℝ, 0 < d ∧ ∀ w ∈ S, d ≤ ‖H w‖ := by
    by_cases hS : S.Nonempty
    · obtain ⟨z, hz, hmin⟩ := hc.exists_isMinOn hS H.continuous.norm.continuousOn
      refine ⟨‖H z‖, norm_pos_iff.mpr ?_, fun _ hw => hmin hw⟩
      intro he
      have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz.1
      have hg := hker z he
      rw [hn, mul_one] at hg
      linarith only [hr, hg, show r + r / 2 ≤ ‖G z‖ from hz.2]
    · exact ⟨1, zero_lt_one, fun w hw => (hS ⟨w, hw⟩).elim⟩
  obtain ⟨d, hd, hsep⟩ := hd
  refine ⟨d, hd, ?_⟩
  intro v
  by_cases h : ‖G v‖ ≤ (r + r / 2) * ‖v‖
  · exact Or.inl h
  right
  have hv : v ≠ 0 := by
    rintro rfl
    simp at h
  have hpos := norm_pos_iff.mpr hv
  have hunit : ‖v‖⁻¹ • v ∈ S := by
    constructor
    · rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    · change r + r / 2 ≤ ‖G (‖v‖⁻¹ • v)‖
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        ← div_eq_inv_mul, le_div_iff₀ hpos]
      exact (lt_of_not_ge h).le
  have hb := hsep _ hunit
  rwa [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    ← div_eq_inv_mul, le_div_iff₀ hpos] at hb

/-- If `Dg` has norm at most `r` on the kernel of `Dh` at `p`, then in a
neighborhood of `p` the change in `g` is controlled either by twice that
rate times the displacement, or by a constant times the change in `h`. -/
theorem windowLinear {p : E} {g : E → U} {h : E → V}
    (hg : HasFDerivAt g G p) (hh : HasFDerivAt h H p)
    (hr : 0 < r) (hker : ∀ v, H v = 0 → ‖G v‖ ≤ r * ‖v‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in 𝓝 p,
      dist (g q) (g p) ≤ 2 * r * dist q p ∨ dist (g q) (g p) ≤ C * dist (h q) (h p) := by
  obtain ⟨d, hd, hsep⟩ := windowLinear_separation hr hker
  have hd' : 0 < d / 2 := half_pos hd
  have hb : 0 < r / 2 + ‖G‖ := add_pos_of_pos_of_nonneg (half_pos hr) (norm_nonneg _)
  refine ⟨(r / 2 + ‖G‖) / (d / 2), div_pos hb hd', ?_⟩
  filter_upwards [hg.isLittleO.def (half_pos hr), hh.isLittleO.def hd'] with q hq hq'
  simp only [dist_eq_norm]
  have hg' := (norm_le_norm_sub_add (g q - g p) (G (q - p))).trans (add_le_add hq le_rfl)
  rcases hsep (q-p) with hsmall | hlarge
  · left
    linarith only [hg', hsmall]
  right
  have hlow : d / 2 * ‖q - p‖ ≤ ‖h q - h p‖ := by
    have h := norm_le_norm_add_norm_sub (h q - h p) (H (q - p))
    linarith only [h, hq', hlarge]
  calc
    _ ≤ (r / 2 + ‖G‖) * ‖q - p‖ := by
      rw [add_mul]
      exact hg'.trans (add_le_add le_rfl (G.le_opNorm _))
    _ = (r / 2 + ‖G‖) / (d / 2) * (d / 2 * ‖q - p‖) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hd'.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (div_pos hb hd').le

end InvariantGraphs
