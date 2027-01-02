module

public import Billiards.OpticsBranches
public import Billiards.OpticsCurvature

@[expose] public section

/-!
# The optical input for the smooth construction

The constants, reference sides, and normalized holomorphic errors are
all obtained from the Euclidean circular chains. The cap radius is
arbitrary in a fixed small interval. The strip can subsequently be
shrunk and the depth made arbitrarily large.
-/

noncomputable section

namespace Billiards.Optics.CRow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Frame E} {ρ ε L : ℝ}

theorem Planar.supply_of_bounds (h : Planar f) (H : Scope ε L)
    (hr : |ρ| ≤ (1:ℝ)/1024) (hs : |ρ| < ε)
    (hk : constant ε L * |ρ| ≤ size ε L / 4096) : Supply f ρ := by
  obtain ⟨A,B,ha⟩ := f.exists_reference hr
  refine ⟨A,B,constant ε L,size ε L/8,by linarith [H.one_le],
    by linarith [H.size_pos],?_⟩
  intro δ hδ hu
  exact ⟨h.arcs H ha hs hk hu,fun W hw l M hM =>
    h.branches H ha hs (by linarith) W hw l M hM⟩

/-- For every planar orthonormal frame all sufficiently small positive
cap radii support the uniform simultaneous optical data. -/
theorem Planar.supply (h : Planar f) :
    ∃ r > (0:ℝ), ∀ ρ : ℝ, 0 < ρ → ρ < r → Supply f ρ := by
  obtain ⟨ε,L,H⟩ := scope_exists
  have he := H.pos
  have hl : 0 < constant ε L := by linarith [H.one_le]
  have hw := H.size_pos
  refine ⟨min (min ((1:ℝ)/1024) ε) (size ε L/(4096*constant ε L)),by positivity,?_⟩
  intro ρ hρ hs
  obtain ⟨hr,hk⟩ := lt_min_iff.mp hs
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hr
  rw [lt_div_iff₀ (by positivity : 0 < 4096*constant ε L)] at hk
  apply h.supply_of_bounds H
  · rw [abs_of_pos hρ]
    exact h₁.le
  · rw [abs_of_pos hρ]
    exact h₂
  · rw [abs_of_pos hρ]
    linarith

theorem plane_supply : ∃ r > (0:ℝ), ∀ ρ : ℝ, 0 < ρ → ρ < r → Supply plane ρ :=
  plane_spans.supply

/-- The cap may be chosen dyadic, with any sufficiently large exponent. -/
theorem Planar.dyadic_supply (h : Planar f) :
    ∃ k : ℕ, ∀ n : ℕ, k ≤ n →
      |((2:ℝ)^n)⁻¹| ≤ 1/1024 ∧ Supply f ((2:ℝ)^n)⁻¹ := by
  obtain ⟨r,hr,hs⟩ := h.supply
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
  have hu : 0 < min r (1/1024) := lt_min hr (by norm_num)
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hu))
  refine ⟨k,?_⟩
  intro n hn
  have hv : (2:ℝ)⁻¹ ^ n < min r (1/1024) := hk n hn
  rw [inv_pow] at hv
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hv
  exact ⟨by rw [abs_of_pos (by positivity)]; exact hb.le, hs _ (by positivity) ha⟩

end Billiards.Optics.CRow
