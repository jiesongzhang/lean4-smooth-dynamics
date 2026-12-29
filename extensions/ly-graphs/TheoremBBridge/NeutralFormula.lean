import TheoremBBridge.NeutralDisks
import LedrappierYoung.SubordinateFormula

/-!
# Disk formula with a positive terminal cutoff

The data follow `DiskFormula` with the sign of the last cutoff changed.
For this reason the terminal atoms below are the intersections of the
observed past with the leaf for the sum of all positive exponent spaces.
The positive exponents alone contribute to the entropy formula.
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

open SmoothDynamics.FastLeaves SmoothDynamics.Subordinate

variable [IsProbabilityMeasure μ] [CompactSpace X] [BorelSpace X]
    {I : Type} [MeasurableSpace I]

/-- At every exponent, the admissible disk rates form a nonempty interval.
The dimension of the parameter space is the rank of the whole fast sum
through that exponent. The disk and its local radius can depend on the
chosen rate and base point. -/
def NeutralDiskFormula (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ X)
    (U : Set X) (lam : Fin k → ℝ)
    (E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (rank : Finset (Fin k) → ℕ) (w : X → I) : Prop :=
  ∃ (q : ℕ) (τ : ℕ → ℝ) (β : ℝ) (W : Set X) (L : ℕ → Label X) (δ : ℕ → ℝ),
      (∀ j, 0 < lam j ↔ j.val < q) ∧ (0 < τ q ∧ q ≤ k) ∧ 0 < β ∧
      (∀ j, 0 < lam j → max β (τ (j.val+1)) < lam j ∧ ∀ l > j, lam l < τ (j.val+1)) ∧
      Measurable w ∧ MeasurableSet W ∧ (∀ᵐ x ∂μ, x ∈ W) ∧ W ⊆ U ∧
      (∀ x, T x ∈ W ↔ x ∈ W) ∧ (∀ i, i < q → (L (i+1)).alg ≤ (L i).alg) ∧
      (∀ i, 1 ≤ i → i ≤ q → ObservationData μ T (L i) (flagEntropy μ T L i)) ∧
      (flagEntropy μ T L q : EReal) = ksEntropy μ T ∧
      (∀ i, 1 ≤ i → i ≤ q → ∀ x ∈ W, ∀ y ∈ W,
        (L i).l x = (L i).l y ↔ past T w x = past T w y ∧ y ∈ leaf T (τ i) x) ∧
      (∀ j, 0 < lam j → ∀ v, max β (τ (j.val+1)) < v → v < lam j →
        SubordinateAt μ T W (L (j.val+1)) v ∧
        ∀ᵐ x ∂μ, AtomDisk T W (L (j.val+1)) v
          (EuclideanSpace ℝ (Fin (rank (Finset.Iic j)))) x) ∧
      δ 0 = 0 ∧ (∀ᵐ x ∂μ, ∀ i, 1 ≤ i → i ≤ q → Exact ((L i).law μ x) (δ i)) ∧
      ksEntropy μ T = ((∑ j : Fin k with 0 < lam j,
        lam j * (δ (j.val+1) - δ j.val) : ℝ) : EReal) ∧
      ∀ x ∈ U,
        (∀ j, rank (Finset.Iic j) = Module.finrank ℝ
          (⨆ i ∈ Finset.Iic j, E i x : Submodule ℝ (EuclideanSpace ℝ (Fin d)))) ∧
        (∀ j, 0 < lam j → 0 ≤ δ (j.val+1) - δ j.val ∧
          δ (j.val+1) - δ j.val ≤ Module.finrank ℝ (E j x) ∧
          flagEntropy μ T L (j.val+1) - flagEntropy μ T L j.val =
            lam j * (δ (j.val+1) - δ j.val)) ∧
        let S := Finset.univ.filter (fun j => 0 < lam j)
        let bound := ∑ j ∈ S, lam j * Module.finrank ℝ (E j x)
        ksEntropy μ T ≤ (bound : EReal) ∧
        (ksEntropy μ T = (bound : EReal) ↔ δ q =
          Module.finrank ℝ (⨆ j ∈ S, E j x : Submodule ℝ (EuclideanSpace ℝ (Fin d))))

namespace RegularSplitting

variable (R : RegularSplitting μ T A U k lam E rank)

include R in
theorem neutral_disk_formula [StandardBorelSpace I] [Countable I]
    {L N : ℝ≥0} (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (hT : LipschitzWith L T) (hi : LipschitzWith N T.symm) (hmesh : HasMesh X)
    (H : NeutralCuts lam q τ χ t idx (Real.log (max 1 (L:ℝ))))
    {β s : ℝ} (hβ : 0 < β)
    {w : X → I} (hw : Measurable w) (hbr : BoundedBranches T.toEquiv w)
    (hc : ClearPast μ T.toEquiv w univ β) (hs₀ : 0 < s) (hd : LeafDecay μ T.toEquiv w (τ q) s)
    {m₀ n₀ : ℕ} (hn : NeutralRefinements μ T.toEquiv (τ q) m₀ n₀)
    (hsmall : ∀ i, i < q → β < χ (i+1)) :
    NeutralDiskFormula μ T.toEquiv U lam E rank w := by
  obtain ⟨V, W, A', δ, hV, hL, hδ, hr, hdisc⟩ :=
    R.neutral_disk_flag ht hk hK P F hu hs hball hT hi hmesh H hβ hw hbr hc hs₀ hd hn
  have hr' : ∀ i, i < q → δ (i+1) - δ i ≤ (levelRank rank idx (i+1) : ℝ) :=
    fun i hi => by simpa only [levelRank_succ] using hr i hi
  have hR := entropy_bound_of_flag hδ hr' fun i hi => (max_lt_iff.mp (H.gap i hi)).1
  simp only [levelRank_succ] at hR
  have hsum := H.sum_positive (g := fun i => χ (i+1) * (δ (i+1) - δ i))
    (h := fun j => lam j * (δ (j.val+1) - δ j.val))
    (fun i hi => by rw [H.indices i hi, H.rates i hi])
  have hbound := H.sum_positive (g := fun i => χ (i+1) * (rank {idx i} : ℝ))
    (h := fun j => lam j * (rank {j} : ℝ)) (fun i hi => by rw [H.rates i hi])
  have hdim := H.sum_positive (g := fun i => (rank {idx i} : ℝ))
    (h := fun j => (rank {j} : ℝ)) (fun _ _ => rfl)
  have hqk : q ≤ k := by
    by_contra! hk
    exact (idx k).isLt.ne (H.indices k hk)
  refine ⟨q, τ, β, W, A', δ, H.positives, ⟨H.last, hqk⟩, hβ, ?_, hw, hL.measurable,
    hL.full, hL.subset.trans hV, hL.invariant, hL.nested, hδ.observations,
    hδ.endpoint, ?_, ?_, hδ.zero, hδ.exact, ?_, ?_⟩
  · intro j hj
    have h := (H.positives j).mp hj
    have hidx : idx j.val = j := Fin.ext (H.indices _ h)
    have h₁ := max_lt (hsmall _ h) (max_lt_iff.mp (H.gap _ h)).2
    have h₂ := H.slower _ h
    rw [H.rates _ h, hidx] at h₁
    rw [hidx] at h₂
    exact ⟨h₁, h₂⟩
  · intro i hi hiq x hx y hy
    rw [hL.on_core i hiq x hx y hy, relation, ite_eq_right (by omega : i ≠ 0)]
  · intro j hj
    have h := (H.positives j).mp hj
    have hidx : idx j.val = j := Fin.ext (H.indices _ h)
    have h' := hdisc _ h
    rw [H.rates _ h, hidx] at h'
    exact h'
  · rw [hδ.total, hsum]
  intro x hx
  refine ⟨fun j => ((R.band (Finset.Iic j)).rank x hx).symm, ?_, ?_⟩
  · intro j hj
    have h := (H.positives j).mp hj
    have hidx : idx j.val = j := Fin.ext (H.indices _ h)
    have h₁ := hr _ h
    have h₂ := hδ.step _ h
    rw [hidx, R.singleton_rank hx] at h₁
    rw [H.rates _ h, hidx] at h₂
    exact ⟨hδ.nonneg _ h, h₁, h₂⟩
  · dsimp only at hR ⊢
    rw [hbound, hdim] at hR
    rw [R.dimension_sum hx, Nat.cast_sum]
    simp_rw [← R.singleton_rank hx]
    exact hR


include R in
theorem neutral_subordinate_entropy_dimension (ht : Ergodic T μ)
    (hT : Continuous T) (hi : Continuous T.symm)
    (hK : ∀ x, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv univ D p f B)
    (F : AmbientDerivative univ f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hball : ∀ x, closedBall x u ⊆ D x)
    (hp : ∃ i, 0 < lam i) (hz : ∃ i, lam i = 0) :
    ∃ (m : ℕ) (w : X → ℕ × (Fin m → ℤ)), NeutralDiskFormula μ T.toEquiv U lam E rank w := by
  obtain ⟨L, N, m, π, J, J', hL, hN, hπ, hj, hk, P', F'⟩ :=
    R.ambient_data hT hi hK P F hu hball
  have hb (x : X) (_ : x ∈ U) : closedBall x (min u 1) ⊆ D x :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans (hball x)
  have hmesh := HasMesh.of_bilipschitz hπ hj (isCompact_range hπ.continuous).isBounded
  obtain ⟨q, τ, χ, t, idx, H⟩ := neutral_cuts R.strict hp hz (Real.log (max 1 (L:ℝ)))
  obtain ⟨β, hβ, hsmall⟩ := H.clearance_rate
  obtain ⟨w, s, hs, hw, hbr, hc, hd⟩ :=
    R.neutral_clear_observation ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
      (min_le_right _ _) hb hL hN hπ hj H hβ
  obtain ⟨z,hz⟩ := hz
  obtain ⟨v,hv,hv'⟩ := H.center_margin R.strict hz
  have hn := R.neutral_refinements ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
    (min_le_right _ _) hb hL hπ hj z hz hv' (H.last.trans hv) hv
  exact ⟨m, w, R.neutral_disk_formula ht (le_max_left _ _) hk P' F' (lt_min hu zero_lt_one)
    (min_le_right _ _) hb hL hN hmesh H hβ hw hbr hc hs hd hn hsmall⟩


end RegularSplitting
end LedrappierYoung
