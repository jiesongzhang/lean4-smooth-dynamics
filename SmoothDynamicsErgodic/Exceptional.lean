/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamicsErgodic.FiltrationInfo

/-!
# Entropy of an observation restricted to an exceptional set

A finite observation recorded only on a set of small measure costs arbitrarily
little entropy. The size threshold is uniform over the observations with a
fixed alphabet.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open ErgodicTheory.Entropy

namespace SmoothDynamicsErgodic

private theorem small_negMulLog {q : ℝ} (hq : 0 < q) :
    ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → t < δ →
      Real.negMulLog t ≤ q ∧ Real.negMulLog (1 - t) ≤ q := by
  have h₀ : Tendsto Real.negMulLog (𝓝 0) (𝓝 0) := by
    simpa using Real.continuous_negMulLog.tendsto 0
  have h₁ : Tendsto (fun t : ℝ => Real.negMulLog (1 - t)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id :
        Continuous fun t : ℝ => 1 - t)).tendsto 0
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp
    ((h₀.eventually_lt_const hq).and (h₁.eventually_lt_const hq))
  refine ⟨δ, hδ, fun t ht htd => ?_⟩
  have hm : t ∈ Metric.ball (0 : ℝ) δ := by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht]
  exact ⟨(hd hm).1.le, (hd hm).2.le⟩

variable {X I : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)]

/-- Erase the observation on the large set `K`. Equal codes then either come from
two points of `K` or determine equal original symbols. -/
theorem exceptional_entropy {Y : X → I} {ε : ℝ} (hY : Measurable Y) (hε : 0 < ε) :
    ∃ δ > 0, ∀ K : Set X, MeasurableSet K → μ.real Kᶜ < δ →
      ∃ E : X → Option I, ∃ hE : Measurable E,
        entropy μ (symbolPartition μ hE).cells ≤ ε ∧
        ∀ x y, E x = E y → (x ∈ K ∧ y ∈ K) ∨ Y x = Y y := by
  classical
  let q := ε / (Fintype.card (Option I) : ℝ)
  have hc : 0 < (Fintype.card (Option I) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨δ, hδ, hd⟩ := small_negMulLog (div_pos hε hc)
  refine ⟨δ, hδ, fun K hK hmass => ?_⟩
  let E : X → Option I := fun x => if x ∈ K then none else some (Y x)
  have hE : Measurable E :=
    Measurable.ite hK measurable_const ((measurable_of_finite some).comp hY)
  refine ⟨E, hE, ?_, ?_⟩
  · have hcell (i : Option I) : Real.negMulLog (μ.real {x | E x = i}) ≤ q := by
      cases i with
      | none =>
        have he : {x | E x = none} = K := by ext x; simp [E]
        rw [he]
        have h := (hd _ measureReal_nonneg hmass).2
        rwa [probReal_compl_eq_one_sub hK, sub_sub_cancel] at h
      | some i =>
        have hsub : {x | E x = some i} ⊆ Kᶜ := by
          intro x hx hxk
          simp [E, hxk] at hx
        exact (hd _ measureReal_nonneg ((measureReal_mono hsub).trans_lt hmass)).1
    calc
      _ ≤ ∑ _i : Option I, q := Finset.sum_le_sum fun i _ => hcell i
      _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_div_cancel₀ _ hc.ne'
  · intro x y he
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
    · exact Or.inl ⟨hx, hy⟩
    · simp [E, hx, hy] at he
    · simp [E, hx, hy] at he
    · exact Or.inr (by simpa [E, hx, hy] using he)

end SmoothDynamicsErgodic
