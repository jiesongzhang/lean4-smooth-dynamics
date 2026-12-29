import TheoremBBridge.SpectrumExcessOrbit
import LedrappierYoung.SpectralIntervals

/-!
# Decomposition into three sign bands

The two complementary sums below need not be orthogonal. The
noncentral bands may be empty, independently of one another.
-/

open MeasureTheory ErgodicTheory Set Filter SmoothDynamics.PesinBlocks
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung.Excess

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}

local notation "V" => EuclideanSpace ℝ (Fin d)

noncomputable def rising (lam : Fin k → ℝ) := Finset.univ.filter fun i => 0 < lam i
noncomputable def falling (lam : Fin k → ℝ) := Finset.univ.filter fun i => lam i < 0
noncomputable def neutral (lam : Fin k → ℝ) := Finset.univ.filter fun i => lam i = 0

theorem gap (lam : Fin k → ℝ) :
    ∃ a > 0, (∀ i ∈ rising lam, -lam i < -a) ∧ (∀ i ∈ falling lam, lam i < -a) := by
  obtain ⟨c, s, u, _, hu, eu, hu'⟩ :=
    upper_band (rising lam) lam (t := 0) fun _ h => (Finset.mem_filter.mp h).2
  obtain ⟨d, t, v, _, hv, ev, hv'⟩ := upper_band (falling lam) (fun i => -lam i) (t := 0)
    fun _ h => neg_pos.mpr (Finset.mem_filter.mp h).2
  refine ⟨min u v, lt_min hu' hv', ?_, ?_⟩
  · exact fun i hi => ((hu i hi).1.trans_lt eu).trans_le (neg_le_neg (min_le_left _ _))
  intro i hi
  have h := ((hv i hi).1.trans_lt ev).trans_le (neg_le_neg (min_le_right u v))
  rwa [neg_neg] at h

omit [MeasurableSpace X] in
private theorem subband {J I : Finset (Fin k)} (h : ∀ i ∈ J, i ∉ I) {x : X} :
    (⨆ i ∈ J, E i x) ≤ ⨆ i ∈ Iᶜ, E i x :=
  iSup₂_le fun i hi => le_iSup₂_of_le i (Finset.mem_compl.mpr (h i hi)) le_rfl

theorem split (R : RegularSplitting μ T A U k lam E rank) {x : X} (hx : x ∈ U) (v : V) :
    ∃ u w z, v = u + (w + z) ∧ u ∈ (⨆ i ∈ rising lam, E i x) ∧
      w ∈ (⨆ i ∈ falling lam, E i x) ∧ z ∈ (⨆ i ∈ neutral lam, E i x) ∧
      w + z ∈ (⨆ i ∈ (rising lam)ᶜ, E i x) ∧ u + z ∈ (⨆ i ∈ (falling lam)ᶜ, E i x) := by
  let B := fun (I : Finset (Fin k)) => ⨆ i ∈ I, E i x
  have ht : (⨆ i, E i x) ≤ B (rising lam) ⊔ (B (falling lam) ⊔ B (neutral lam)) := by
    refine iSup_le fun i => ?_
    rcases lt_trichotomy (lam i) 0 with hi | hi | hi
    · exact le_sup_of_le_right (le_sup_of_le_left
        (le_iSup₂_of_le i (show i ∈ falling lam by simp [falling,hi]) le_rfl))
    · exact le_sup_of_le_right (le_sup_of_le_right
        (le_iSup₂_of_le i (show i ∈ neutral lam by simp [neutral,hi]) le_rfl))
    exact le_sup_of_le_left (le_iSup₂_of_le i (show i ∈ rising lam by simp [rising,hi]) le_rfl)
  rw [(R.internal x hx).submodule_iSup_eq_top] at ht
  obtain ⟨u, hu, t, ht, rfl⟩ := Submodule.mem_sup.mp (ht (show v ∈ (⊤ : Submodule ℝ V) from Submodule.mem_top))
  obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp ht
  refine ⟨u,w,z,rfl,hu,hw,hz,Submodule.add_mem _ ?_ ?_,Submodule.add_mem _ ?_ ?_⟩
  · exact subband (J := falling lam) (I := rising lam) (fun i hi hi' =>
      (Finset.mem_filter.mp hi).2.not_ge (Finset.mem_filter.mp hi').2.le) hw
  · exact subband (J := neutral lam) (I := rising lam) (fun i hi hi' =>
      (Finset.mem_filter.mp hi').2.ne' (Finset.mem_filter.mp hi).2) hz
  · exact subband (J := rising lam) (I := falling lam) (fun i hi hi' =>
      (Finset.mem_filter.mp hi).2.not_ge (Finset.mem_filter.mp hi').2.le) hu
  exact subband (J := neutral lam) (I := falling lam) (fun i hi hi' =>
    (Finset.mem_filter.mp hi').2.ne (Finset.mem_filter.mp hi).2) hz

end LedrappierYoung.Excess
