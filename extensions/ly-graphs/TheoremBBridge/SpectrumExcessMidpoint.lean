import TheoremBBridge.SpectrumExcessSplit
import TheoremBBridge.SpectrumExcessBand
import TheoremBBridge.SpectrumExcessMeasure

/-!
# A two-sided midpoint estimate for the matrix cocycle

At arbitrarily large common times the distance to the neutral band
is bounded by the two endpoint norms with an exponentially small
coefficient. The times depend on the point, but not on the vector.
-/

open MeasureTheory ErgodicTheory Set Filter SmoothDynamics.PesinBlocks
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung.Excess

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

private theorem regular (R : RegularSplitting μ T A U k lam E rank)
    {x : X} (hx : x ∈ U) (j : ℤ) : orbit T j x ∈ U :=
  ((R.band ∅).transport hx (Submodule.zero_mem _) j).1

theorem midpoint [IsFiniteMeasure μ] (R : RegularSplitting μ T A U k lam E rank)
    (ht : MeasurePreserving T μ μ) :
    ∃ a > 0, ∀ᵐ x ∂μ, ∃ᶠ l : ℕ in atTop,
      ∀ v : V, ∃ z ∈ (⨆ i ∈ neutral lam, E i x), ‖v - z‖ ≤ 2 * scale (-a) l *
        max ‖mat (cocycleZ A T l x) v‖ ‖mat (cocycleZ A T (-l) x) v‖ := by
  obtain ⟨a,ha,hp,hn⟩ := gap lam
  obtain ⟨C, hC, hc, hangle⟩ := R.angles 1 zero_lt_one
  have ang (x : X) (hx : x ∈ U) (I : Finset (Fin k)) :
      ∀ u ∈ (⨆ i ∈ I, E i x), ∀ w ∈ (⨆ i ∈ Iᶜ, E i x), ‖u‖ ≤ C x * ‖u + w‖ := by
    simpa [scale] using hangle x hx 0 I
  obtain ⟨P,hP,heP,btP⟩ :=
    band_test R (rising lam) (fun l => -l) hC hc (a := a) (by
      intro x hx v hv hv'
      obtain ⟨i,hi,_,_,hr,_⟩ := R.rates x hx _ v hv hv'
      exact ⟨_, hp i hi, hr⟩)
  obtain ⟨Q,hQ,heQ,btQ⟩ :=
    band_test R (falling lam) (fun l => l) hC hc (a := a) (by
      intro x hx v hv hv'
      obtain ⟨_,_,j,hj,_,hr⟩ := R.rates x hx _ v hv hv'
      exact ⟨_, hn j hj, by simpa only [backwardOrbitCLM,neg_neg] using hr⟩)
  have both := endpoints (P := fun n x => P n x ∧ Q n x) ht (ht.symm T)
    (fun n => (hP n).inter (hQ n)) ((heP.and heQ).mono fun _ h => h.1.and h.2)
  refine ⟨a,ha,?_⟩
  filter_upwards [R.full,both] with x hx he
  refine he.mono fun l hl v => ?_
  have h₁ : P l (orbit T l x) := by rw [orbit_natCast]; exact hl.1.1
  have h₂ : Q l (orbit T (-l) x) := by rw [orbit_neg_natCast]; exact hl.2.2
  have ho₁ := regular R hx l
  have ho₂ := regular R hx (-l)
  have h₂' := btQ l _ ho₂ h₂
  obtain ⟨u,w,z,rfl,hu,hw,hz,hu',hw'⟩ := split R hx v
  have hs := (scale_pos (-a) l).le
  have hpos := component R hx l (rising lam) (zero_lt_one.trans_le (hc _)) hs
    (ang _ ho₁ _) (btP l _ ho₁ h₁) hu hu'
  have hneg := component R hx (-l) (falling lam) (zero_lt_one.trans_le (hc _)) hs
    (ang _ ho₂ _) (by rw [neg_neg]; exact h₂') hw hw'
  rw [add_left_comm w u z] at hneg
  refine ⟨z,hz,?_⟩
  rw [show u + (w + z) - z = u + w by abel, mul_assoc, two_mul]
  exact (norm_add_le u w).trans (add_le_add
    (hpos.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hs))
    (hneg.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hs)))

end LedrappierYoung.Excess
