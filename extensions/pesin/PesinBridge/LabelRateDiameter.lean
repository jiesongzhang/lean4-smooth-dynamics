import PesinBridge.FastAtoms
import SmoothDynamicsErgodic.ReturnWindow

/-!
# Exponential size of the cylinders of fast atoms

The outer tube bound is uniform on one positive-measure set. Visiting
this set slightly before time n and using the nesting of the cylinders
gives the bound at every sufficiently large n.
-/

open Filter MeasureTheory Metric Set RenormalisationCLT.Pesin
open SmoothDynamics.ConditionalCylinder SmoothDynamicsErgodic.ReturnWindow

namespace InvariantGraphs

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X ≃ X} {s t : ℝ} {P : MeasurablePartition X}

private theorem FastAtoms.diameter_tests (p : FastAtoms μ f t P) (he : Ergodic f μ) :
    ∃ H : ℝ → ℕ → Set X, (∀ s n, MeasurableSet (H s n)) ∧
      (∀ᵐ x ∂μ, ∀ s : ℝ, 0 < s → s < t → ∀ᶠ n : ℕ in atTop, x ∈ H s n) ∧
      ∀ s n, ∀ x ∈ H s n, atom f P.index x n ⊆ closedBall x (Real.exp (-s * n)) := by
  obtain ⟨R, D, hm, hp, hD⟩ := p.block
  let H := fun (s : ℝ) (n : ℕ) =>
    ⋃ m ≤ n, ⋃ (_ : R * Real.exp (-t * m) ≤ Real.exp (-s * n)), f^[m] ⁻¹' D
  refine ⟨H, ?_, ?_, ?_⟩
  · exact fun _ _ => .iUnion fun m => .iUnion fun _ => .iUnion fun _ =>
      (he.measurable.iterate m) hm
  · filter_upwards [ae_hit he hm hp] with x hx s hs hst
    have ht := hs.trans hst
    obtain ⟨u, hlu, hu⟩ := exists_between ((div_lt_one ht).mpr hst)
    have hv := hx u 1 ((div_pos hs ht).trans hlu) hu
    have hgap := sub_pos.mpr ((div_lt_iff₀ ht).mp hlu)
    have hlim := Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hgap)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hv, hlim.eventually (eventually_ge_atTop R)]
      with n hn hR
    obtain ⟨m, h₁, h₂, hm⟩ := hn
    rw [one_mul] at h₂
    have hmn : m ≤ n := Nat.cast_le.mp h₂.le
    refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hmn, mem_iUnion.mpr ⟨?_, hm⟩⟩⟩
    refine (mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le).trans ?_
    simp only [Function.comp_apply, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_lt_mul_of_pos_left h₁ ht]
  · intro s n x hx y hy
    obtain ⟨m, hx⟩ := mem_iUnion.mp hx
    obtain ⟨hmn, hx⟩ := mem_iUnion.mp hx
    obtain ⟨hr, hm⟩ := mem_iUnion.mp hx
    have hy' := SmoothDynamics.ConditionalCylinder.antitone p.increasing x hmn hy
    have hd := hD (f^[m] x) hm (show f^[m] y ∈ P.atom (f^[m] x) from hy') m
    have hi : Function.LeftInverse (⇑f.symm) (⇑f) := f.symm_apply_apply
    rw [hi.iterate m x, hi.iterate m y] at hd
    rw [Metric.mem_closedBall, dist_comm]
    exact hd.trans hr

/-- Only the visits are tested for measurability, so there is no need
to project a set defined by quantifying over the whole cylinder. -/
theorem FastAtoms.diameter_blocks (p : FastAtoms μ f t P) (he : Ergodic f μ)
    (hs : 0 < s) (hst : s < t) :
    ∃ E : ℕ → Set X, (∀ N, MeasurableSet (E N)) ∧ (∀ᵐ x ∂μ, ∃ N, x ∈ E N) ∧
      ∀ N, ∀ x ∈ E N, ∀ n ≥ N, atom f P.index x n ⊆ closedBall x (Real.exp (-s * n)) := by
  obtain ⟨H, hm, hae, hsub⟩ := p.diameter_tests he
  refine ⟨fun N => ⋂ n ≥ N, H s n, fun _ => .iInter fun n => .iInter fun _ => hm s n,
    ?_, fun _ x hx n hn => hsub s n x (mem_iInter₂.mp hx n hn)⟩
  filter_upwards [hae] with x hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx s hs hst)
  exact ⟨N, mem_iInter₂.mpr hN⟩

/-- A single conull set works for all strictly smaller positive rates. -/
theorem FastAtoms.ae_diameter_all (p : FastAtoms μ f t P) (he : Ergodic f μ) :
    ∀ᵐ x ∂μ, ∀ s : ℝ, 0 < s → s < t → ∀ᶠ n : ℕ in atTop,
      atom f P.index x n ⊆ closedBall x (Real.exp (-s * n)) := by
  obtain ⟨_, _, hae, hsub⟩ := p.diameter_tests he
  filter_upwards [hae] with x hx s hs hst
  exact (hx s hs hst).mono fun n hn => hsub s n x hn

theorem FastAtoms.ae_diameter (p : FastAtoms μ f t P) (he : Ergodic f μ)
    (hs : 0 < s) (hst : s < t) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, atom f P.index x n ⊆ closedBall x (Real.exp (-s * n)) :=
  (p.ae_diameter_all he).mono fun _ hx => hx s hs hst

end InvariantGraphs
