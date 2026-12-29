import PesinBridge.WindowTracking

/-!
# Closed fast relations on compact blocks

Backward window tracking detects limits of fast pairs by observing each
pair sufficiently far in its own past. Lusin blocks keep the tracking
constants bounded and make the base labels continuous. The graph itself
need not be continuous on these blocks.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace InvariantGraphs

variable {X Z : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [MetricSpace Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {a : X → ℕ → Bool}
    {f : X ≃ X} {F : Z ≃ Z} {φ : X → Z} {c τ : ℝ}

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [MetricSpace X] in
theorem fast_window_exists
    (hφ : Function.Semiconj φ f F) (hc : c < τ)
    {x y : X} (hleaf : φ y ∈ FastLeaf F τ (φ x)) (n : ℕ) :
    ∃ j : ℕ, n ≤ j ∧ dist (φ (f.symm^[j] x)) (φ (f.symm^[j] y)) ≤
      2 * Real.exp (-c * (j : ℝ)) := by
  have hi : Function.Semiconj φ f.symm F.symm := by
    intro z
    apply F.injective
    rw [← hφ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [fastLeaf_eq] at hleaf
  have hdist := SmoothDynamics.FastLeaves.eventually_dist_lt hleaf
    (R := fun j => 2 * Real.exp (-c * (j : ℝ))) (show (0 : ℝ) < 2 by norm_num)
    (Eventually.of_forall fun j =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hc.le) (Nat.cast_nonneg j))) (by norm_num))
  obtain ⟨j, hj, hd⟩ := ((eventually_ge_atTop n).and hdist).exists
  refine ⟨j, hj, ?_⟩
  rw [hi.iterate_right j x, hi.iterate_right j y]
  exact hd.le

/-- A countable conull compact cover on which the equal-label lifted fast
relation is closed, including pairs from different compact blocks. -/
theorem WindowTracking.closed_cover (ht : WindowTracking μ f F τ φ a c)
    (hφ : Function.Semiconj φ f F) (ha : Measurable a) (hc : c < τ) :
    ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ (∀ᵐ x ∂μ, ∃ n, x ∈ K n) ∧
      (∀ i j, IsClosed {p : X × X | p.1 ∈ K i ∧ p.2 ∈ K j ∧
        a p.1 = a p.2 ∧ φ p.2 ∈ FastLeaf F τ (φ p.1)}) := by
  obtain ⟨G, U, hG, hU, htrack⟩ := ht
  choose K hK hKU hcont hsmall using fun n : ℕ =>
    exists_compact_continuousOn_of_ae_mem (hG.prodMk ha) hU
      (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n))
  refine ⟨K, hK, ?_, ?_⟩
  · rw [ae_iff]
    apply le_bot_iff.mp
    refine ge_of_tendsto ENNReal.tendsto_inv_nat_nhds_zero (.of_forall fun n => ?_)
    refine (measure_mono ?_).trans (hsmall n).le
    exact fun x hx hxn => hx ⟨n,hxn⟩
  intro i j
  obtain ⟨J, hJ⟩ := ((hK i).image_of_continuousOn (hcont i).fst).bddAbove
  apply IsSeqClosed.isClosed
  intro u p hu hp
  have hx : Tendsto (fun n => (u n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hp
  have hy : Tendsto (fun n => (u n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hp
  have hxK : ∀ᶠ n in atTop, (u n).1 ∈ K i := .of_forall fun n => (hu n).1
  have hyK : ∀ᶠ n in atTop, (u n).2 ∈ K j := .of_forall fun n => (hu n).2.1
  have hxi := (hK i).isClosed.mem_of_tendsto hx hxK
  have hyj := (hK j).isClosed.mem_of_tendsto hy hyK
  refine ⟨hxi, hyj, ?_, ?_⟩
  · have h₁ := ((hcont i).snd p.1 hxi).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hx,hxK⟩)
    have h₂ := ((hcont j).snd p.2 hyj).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hy,hyK⟩)
    exact tendsto_nhds_unique (h₁.congr fun n => (hu n).2.2.1) h₂
  · choose k hk hd using fun n => fast_window_exists hφ hc (hu n).2.2.2 n
    exact htrack J _ _ k _ _ (tendsto_atTop_mono hk tendsto_id) hx hy fun n =>
      ⟨hKU i (hu n).1, hJ ⟨_, (hu n).1, rfl⟩, (hu n).2.2.1, hd n⟩

end InvariantGraphs
