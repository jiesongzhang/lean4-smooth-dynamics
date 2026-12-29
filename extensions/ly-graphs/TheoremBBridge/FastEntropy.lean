import TheoremBBridge.CenterRates

/-!
# Identifying the first partial entropy independently of the flag

For any two increasing generating fast partitions at the same positive
rate, comparison in both directions gives equality. This lets us state
the graph theorem for an arbitrary realization of the fastest entropy.
-/

open MeasureTheory Filter Set Bundle Manifold ErgodicTheory.Entropy
open InvariantGraphs InvariantGraphs.SpectralOrder InvariantGraphs.LedrappierYoung
open SmoothDynamics.Frame SmoothDynamics.LocalDimension
open scoped ENNReal NNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))

variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {F : Y ≃ᵐ Y}
    {L B : Label Y} {k d q : ℕ} {lam : Fin k → ℝ} {a h t : ℝ}

/-- A value of the partial entropy, witnessed by an increasing,
generating partition subordinate to the fast sets at the given rate. -/
def FastEntropy (ν : Measure Y) [IsProbabilityMeasure ν] (F : Y ≃ᵐ Y)
    (a h : ℝ) : Prop :=
  ∃ L : Label Y, FastPartition ν F.toEquiv a L ∧ ObservationData ν F L h

theorem FastEntropy.unique (S : LeafSpectrum ν F.toEquiv (range lam))
    (he : MeasurePreserving F ν ν) (hi : Continuous F.symm)
    (ha : 0 < a) (hr : a ∈ range lam) (hfin : ksEntropy ν F ≠ ⊤)
    (H : FastEntropy ν F a h) (J : FastEntropy ν F a t) : h = t := by
  obtain ⟨_, A, ho⟩ := H
  obtain ⟨_, B, ht⟩ := J
  have hmin : IsLeast (range lam ∩ Ici a) a := ⟨⟨hr, self_mem_Ici⟩, fun _ hx => hx.2⟩
  have hp : MeasurePreserving id ν ν := MeasurePreserving.id ν
  have h : Function.Semiconj id F F := fun _ => rfl
  exact le_antisymm (A.entropy_le B S he he hp h LipschitzWith.id hi ho ht ha hmin rfl hfin)
    (B.entropy_le A S he he hp h LipschitzWith.id hi ht ho ha hmin rfl hfin)

variable [ChartedSpace V(d) Y] [IsManifold I(d) 1 Y]
    [RiemannianBundle (fun x : Y => TangentSpace I(d) x)]
    [IsContinuousRiemannianBundle V(d) (fun x : Y => TangentSpace I(d) x)]
    {U : Set Y} {W : ∀ x : Y, Fin d → Submodule ℝ (TangentSpace I(d) x)}
    {r : Fin d → ℝ} {A : ℕ → Label Y} {δ : ℕ → ℝ}

theorem UnstableFlag.simple_bound (G : UnstableFlag ν F U r W q A δ)
    (S : TangentSpectrum ν F U r W) (i : Fin d) (hi : 0 < r i) :
    δ (i.val+1) - δ i.val ≤ 1 := by
  obtain ⟨x, hx⟩ := S.full.exists
  simpa only [S.rank_one x hx, Nat.cast_one] using (G.step i hi).2.1 x hx

theorem UnstableFlag.first_bound (G : UnstableFlag ν F U r W q A δ)
    (S : TangentSpectrum ν F U r W) (hd : 0 < d) (hi : 0 < r ⟨0, hd⟩) :
    flagEntropy ν F.toEquiv A 1 ≤ r ⟨0, hd⟩ := by
  have h₀ : flagEntropy ν F.toEquiv A 0 = 0 := rfl
  have h₁ := (G.step _ hi).2.2
  change flagEntropy ν F.toEquiv A 1 - flagEntropy ν F.toEquiv A 0 =
    r ⟨0, hd⟩ * (δ 1 - δ 0) at h₁
  rw [h₀, sub_zero] at h₁
  rw [h₁]
  exact mul_le_of_le_one_right hi.le (G.simple_bound S _ hi)

end LedrappierYoung
