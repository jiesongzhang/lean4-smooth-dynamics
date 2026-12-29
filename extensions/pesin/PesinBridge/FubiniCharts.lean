import PesinBridge.ReturnPacking
import PesinBridge.FastBoxShrink

/-!
# Fast Fubini from charts along finite return segments

Shrink the plaque window inside the given positive compact set. The
new window fits the tracking radius of each packet, and twice the
enlarged packet radius fits the comparison chart. Both scales are
fixed before choosing a return time or a center.
-/

open Set MeasureTheory SmoothDynamics.Pesin
open scoped NNReal MeasureTheory
open RenormalisationCLT.Pesin.Maldonado

namespace InvariantGraphs.FastBox

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {f : X ≃ X}
    {k du : ℕ} {τ a l K δ β t s R B : ℝ} (b : FastBox μ f τ k du)

/-- One Euclidean coordinate map works for all return endpoints in the box. -/
theorem exists_euclidean_coordinates :
    ∃ (c : X → Eu k) (P Q : ℝ≥0), LipschitzOnWith P c b.D ∧
      ∀ x ∈ b.D, ∀ y ∈ b.D, dist x y ≤ Q * dist (c x) (c y) := by
  let e : Coord du (k-du) ≃L[ℝ] Eu k :=
    ContinuousLinearEquiv.ofFinrankEq (b.dim.trans finrank_euclideanSpace_fin.symm)
  obtain ⟨P, hp⟩ := b.lip
  obtain ⟨Q, hq⟩ := b.lower
  refine ⟨fun x => e (b.π x, b.ρ x), _, Q * ‖e.symm.toContinuousLinearMap‖₊,
    e.toContinuousLinearMap.lipschitzWith.comp_lipschitzOnWith hp, ?_⟩
  intro x hx y hy
  have h := e.symm.toContinuousLinearMap.lipschitzWith.dist_le_mul
    (e (b.π x, b.ρ x)) (e (b.π y, b.ρ y))
  simp only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h
  rw [NNReal.coe_mul, mul_assoc]
  exact (hq x hx y hy).trans (mul_le_mul_of_nonneg_left h Q.coe_nonneg)

variable [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]

/-- Charts are needed only at centers and times which return to the prescribed
positive compact subset. The choice of chart may depend on both. -/
theorem fastFubini_of_charts (he : Ergodic f μ) (hi : Continuous f.symm)
    {L : ℝ≥0} (hlip : LipschitzWith L f) (hvol : μ ≪ (μH[(k : ℝ)] : Measure X))
    (ht : t ≤ s) (hs : s < τ) (hB : 1 ≤ B) (hR : 0 < R)
    (hl : Real.exp l + δ ≤ Real.exp t) (ha : Real.exp t ≤ Real.exp a - δ)
    (hp : ∀ G > (0 : ℝ), ∃ J > (0 : ℝ), UniformPatches du (k-du) a l K δ β t G J)
    {V : Set X} (hv : V ⊆ b.A) (hc : IsCompact V) (hpos : 0 < μ V)
    (hchart : ∀ x ∈ V, ∀ n : ℕ, f.symm^[n] x ∈ V →
      Nonempty (ReturnChart f b.D (fun y => (b.π y, b.ρ y)) a l K δ β t s R B n x)) :
    FastFubini μ f τ du := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  let G := R / (2 * (2 + B))
  let H := G / B
  have hG : 0 < G := by unfold G; positivity
  have hH : 0 < H := div_pos hG hB₀
  have hscale : 2 * ((2 + B) * G) ≤ R := by
    rw [← mul_assoc]
    exact le_of_eq (mul_div_cancel₀ R (by positivity))
  have hsmall : B * H ≤ G := le_of_eq (mul_div_cancel₀ G hB₀.ne')
  obtain ⟨d, hd, _, hD, hπ, hρ, _, _, hpl⟩ := b.shrink hi hv hc hpos hs hH
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero d.pos.ne'
  have hw : d.π x ∈ d.B := interior_subset (d.window x hx)
  obtain ⟨J, _, hj⟩ := hp G hG
  obtain ⟨c, P, Q, hpc, hqc⟩ := d.exists_euclidean_coordinates
  apply d.fastFubini_of_return_packing he hi hlip hvol hw hj
  apply d.returnPacking_of_charts hi hw ht hB hG hscale hH hsmall
    (fun y hy => hpl y hy _ hw) hl ha c hpc hqc
  intro y hy n hn
  rw [hD, hπ, hρ]
  exact hchart y (hd hy) n (hd hn)

end InvariantGraphs.FastBox
