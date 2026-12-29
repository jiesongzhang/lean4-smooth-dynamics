import TheoremBBridge.NeutralDelay
import TheoremBBridge.NeutralEntropy
import TheoremBBridge.NeutralCuts
import LedrappierYoung.DiskFlag

/-!
# Positive flag when the splitting includes a zero exponent

The fixed observation gives clearance and decay on the terminal leaf.
The family of additional observations supplies only the entropy bound.
The actual tower uses the fixed observation at all positive levels.
-/

open MeasureTheory Set Filter ErgodicTheory Metric
open InvariantGraphs InvariantGraphs.LedrappierYoung ErgodicTheory.Entropy
open scoped Matrix.Norms.L2Operator NNReal

namespace LedrappierYoung

open Recurrent

variable {X : Type} [MeasurableSpace X] [MetricSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {D : X → Set X} {p : X → X → EuclideanSpace ℝ (Fin d)}
    {f : X → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B K M α u ζ : ℝ} {q : ℕ} {τ χ t : ℕ → ℝ} {idx : ℕ → Fin k}

local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

variable [IsProbabilityMeasure μ] [CompactSpace X] [BorelSpace X]

namespace RegularSplitting

variable (R : RegularSplitting μ T A U k lam E rank)
    {L N J K' : ℝ≥0} {m : ℕ} {π : X → Fin m → ℝ}


omit [CompactSpace X] [BorelSpace X] in
include R in
theorem neutral_delayed_flag (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (hT : LipschitzWith L T) (H : NeutralCuts lam q τ χ t idx (Real.log (max 1 (L:ℝ))))
    (hζ : 0 < ζ) :
    DelayedFlag μ T.toEquiv q τ χ t (levelRank rank idx) ζ := by
  have htop : (L : ℝ) ≤ Real.exp (τ 0) := (le_max_right _ _).trans
    ((Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left _ _))).mp H.top)
  refine ⟨fun x y => (hT.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right htop dist_nonneg),
    H.gap, H.above, H.margin, ?_⟩
  intro i hi a b ha ha' hb hb'
  rw [levelRank_succ]
  have hχ := (max_lt_iff.mp (H.gap i hi)).1
  rw [H.rates i hi] at hχ ha' hb
  exact (R.local_estimates ht hk hK P F hu hs hball (idx i) hχ (H.faster i hi)
    (H.slower i hi) (max_lt_iff.mp ha).2 ha' hb (hb'.trans (H.margin i hi)) hζ).control


include R in
theorem neutral_clear_observation (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (hT : LipschitzWith L T) (hback : LipschitzWith N T.symm)
    (hπ : LipschitzWith K' π) (hj : AntilipschitzWith J π)
    (H : NeutralCuts lam q τ χ t idx (Real.log (max 1 (L:ℝ)))) {β : ℝ} (hβ : 0 < β) :
    ∃ (w : X → ℕ × (Fin m → ℤ)) (s : ℝ), 0 < s ∧ Measurable w ∧
      BoundedBranches T.toEquiv w ∧ ClearPast μ T.toEquiv w univ β ∧
      LeafDecay μ T.toEquiv w (τ q) s := by
  obtain ⟨i, hi⟩ : ∃ i, i + 1 = q := ⟨q - 1, by have := H.count; omega⟩
  have hi' : i < q := by omega
  have htau : 0 < τ (i+1) := hi.symm ▸ H.last
  have hχ := (max_lt_iff.mp (H.gap i hi')).1
  have hgap := (H.above i hi').trans (H.margin i hi')
  have hχ' := (max_lt_iff.mp (H.gap i hi')).2
  rw [H.rates i hi'] at hχ hgap hχ'
  obtain ⟨a, ha, ha'⟩ := exists_between hχ'
  let v := min (τ (i+1) / 2) (β / 2)
  have hv : 0 < v := lt_min (half_pos htau) (half_pos hβ)
  have hvτ : v < τ (i+1) := (min_le_left _ _).trans_lt (half_lt_self htau)
  have hvβ : v < β := (min_le_right _ _).trans_lt (half_lt_self hβ)
  have hva : 2*v < a := by linarith only [ha, show v ≤ τ (i+1)/2 from min_le_left _ _]
  obtain ⟨Z, r, C, hZ, hm, hr, hC, hw⟩ :=
    R.leaf_tube ht hk hK P F hu hs hball (idx i) hχ
      (H.faster i hi') (H.slower i hi') hgap ha ha' hv
  obtain ⟨w, hw', hbr, hc, hd⟩ := leaf_observation hw (Ergodic.symm (e := T) ht)
    hT hback hπ hj hZ hm hr hC hv hvτ ha hva hvβ
  rw [hi] at hd
  exact ⟨w, a, htau.trans ha, hw', hbr, hc, hd⟩

include R in
/-- Realize the positive levels and the entropy endpoint on a single
regular core. No second observation appears in these labels. -/
theorem neutral_disk_flag {I : Type} [MeasurableSpace I] [StandardBorelSpace I] [Countable I]
    (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (hT : LipschitzWith L T) (hi : LipschitzWith N T.symm) (hmesh : HasMesh X)
    (H : NeutralCuts lam q τ χ t idx (Real.log (max 1 (L:ℝ))))
    {β s : ℝ} (hβ : 0 < β)
    {w : X → I} (hw : Measurable w) (hbr : BoundedBranches T.toEquiv w)
    (hc : ClearPast μ T.toEquiv w univ β) (hs₀ : 0 < s) (hd : LeafDecay μ T.toEquiv w (τ q) s)
    {m₀ n₀ : ℕ} (hn : NeutralRefinements μ T.toEquiv (τ q) m₀ n₀) :
    ∃ V W A' δ, V ⊆ U ∧ Tower μ T.toEquiv w V q τ χ W A' ∧
      FlagFormula μ T.toEquiv A' q χ δ ∧
      (∀ i, i < q → δ (i+1) - δ i ≤ (rank {idx i} : ℝ)) ∧
      ∀ i, i < q → ∀ u, max β (τ (i+1)) < u → u < χ (i+1) →
        SubordinateAt μ T.toEquiv W (A' (i+1)) u ∧
        ∀ᵐ x ∂μ, AtomDisk T.toEquiv W (A' (i+1)) u
          (EuclideanSpace ℝ (Fin (rank (Finset.Iic (idx i))))) x := by
  have hflag := R.neutral_delayed_flag ht hk hK P F hu hs hball hT H (half_pos hs₀)
  have hi' : ∃ M : ℝ, 0 < M ∧ ∀ x y, dist (T.symm x) (T.symm y) ≤ M * dist x y :=
    ⟨max 1 (N:ℝ), zero_lt_one.trans_le (le_max_left _ _), fun x y =>
      (hi.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
  obtain ⟨V, hsub, Hflag⟩ := hflag.on_leaf ht hi.continuous hi' hd (half_lt_self hs₀) R.set R.full
  obtain ⟨W, A', hW⟩ := Hflag.data.exists_tower ht hi.continuous hw
  obtain ⟨δ,hδ,hr⟩ := hW.formula_of_refinements ht hw hbr H.count hn hmesh Hflag.mixed
  refine ⟨V,W,A',δ,hsub,hW,hδ,fun i hi => by simpa only [levelRank_succ] using hr i hi, ?_⟩
  intro i hiq f₀ hf hf'
  obtain ⟨v, hfv, hv⟩ := exists_between hf'
  have hei : Ergodic T.toEquiv.symm μ := Ergodic.symm (e := T) ht
  have hbc : ClearPast μ T.toEquiv w V f₀ := by
    filter_upwards [hc.mono (max_lt_iff.mp hf).1.le] with x hx
    obtain ⟨r, hr, he⟩ := hx
    exact ⟨r, hr, fun y _ => he y trivial⟩
  refine ⟨hW.subordinate hei _ (Nat.succ_pos i) hiq (max_lt_iff.mp hf).2.le hf' hbc, ?_⟩
  have hv' := hv
  rw [H.rates i hiq] at hv'
  have hD := R.inclusive_disk ht hk hK P F hu hs hball hi.continuous (idx i)
    (H.slower i hiq) (max_lt (hβ.trans (max_lt_iff.mp hf).1) (max_lt_iff.mp hf).2) hfv hv'
  exact hW.atom_disk hei hi.continuous hc hβ _ (Nat.succ_pos i) hiq hf hfv hv
    (mul_pos (by norm_num) (zero_lt_one.trans_le P.size)) hD

end RegularSplitting
end LedrappierYoung
