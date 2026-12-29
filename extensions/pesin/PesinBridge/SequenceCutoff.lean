import PesinBridge.GapSequence
import PesinBridge.Nonlinear

/-!
# From local chart steps to global gap sequences

Cut off the nonlinear remainders at tempered radii. The global sequence
keeps the exact derivative of the original forward and inverse maps at
the origin. Both error bounds can be made arbitrarily small without
changing the linear rates or operator bounds.
-/

open Set Metric
open RenormalisationCLT.PesinCharts RenormalisationCLT.Pesin.Maldonado

namespace SmoothDynamics.Pesin

variable {du ds : ℕ} {a b K β ε δ : ℝ} {M : Type*} [MetricSpace M]
  {T : M ≃ M} {L : ℤ → Coord du ds ≃L[ℝ] Coord du ds}
  {Φ : ℤ → OpenPartialHomeomorph (Coord du ds) M}

/-- The global extensions agree with the local representatives throughout
the chosen balls. The common linear bound is independent of the cutoff. -/
theorem LocalSteps.exists_gapSequence
    (C : LocalSteps (U := Eu du) (S := Eu ds) T L Φ β ε)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hδ : 0 < δ) (hK : 1 ≤ K)
    (hn : ∀ i, ‖(L i).toContinuousLinearMap‖ ≤ K)
    (hi : ∀ i, ‖(L i).symm.toContinuousLinearMap‖ ≤ K)
    (hu : ∀ i (u : Eu du), (L i (u, 0)).2 = 0 ∧
      Real.exp a * ‖u‖ ≤ ‖(L i (u, 0)).1‖)
    (hs : ∀ i (v : Eu ds), (L i (0, v)).1 = 0 ∧
      ‖(L i (0, v)).2‖ ≤ Real.exp b * ‖v‖) :
    ∃ (S : GapSequence du ds a b K δ) (ρ : ℤ → ℝ), S.β = β / 2 ∧
      (∀ i, 0 < ρ i ∧ ρ i ≤ min 1 (C.s / 2) ∧ C.K i * ρ i ≤ 1) ∧
      (∀ i, Real.exp (-(ε / (β / 2))) * ρ i ≤ ρ (i + 1) ∧
        ρ (i + 1) ≤ Real.exp (ε / (β / 2)) * ρ i) ∧
      (∀ i, EqOn (S.F i) (C.f i) (closedBall 0 (ρ i))) ∧
      (∀ i, fderiv ℝ (S.F i) 0 = (L i).toContinuousLinearMap) ∧
      (∀ i, fderiv ℝ (S.F i).symm 0 = (L i).symm.toContinuousLinearMap) := by
  let Z : ℤ ≃ᵐ ℤ := ⟨Equiv.addRight 1, measurable_of_countable _, measurable_of_countable _⟩
  obtain ⟨ρ, _, hr, ht, g, hg⟩ := exists_tempered_smooth_extensions
    (R := (univ : Set ℤ)) Z (measurable_of_countable C.K) C.K_one (σ := ε)
    C.next C.prev hβ hβ' C.s_pos C.B_pos.le hδ (fun i => L i) (fun i => C.f i)
    C.G (fun i => C.inv_bound i) (fun i => C.zero i) (fun i => C.linear i)
    (fun i => C.c1 i) (fun i => C.holder i)
  let G (i : ℤ) := g ⟨i, mem_univ i⟩
  have facts (i : ℤ) := hg ⟨i, mem_univ i⟩
  have hD (i : ℤ) : fderiv ℝ (G i) 0 = (L i).toContinuousLinearMap :=
    (facts i).2.2.2.2.1
  have hI (i : ℤ) : fderiv ℝ (G i).symm 0 = (L i).symm.toContinuousLinearMap :=
    (facts i).2.2.2.2.2.1
  let S : GapSequence du ds a b K δ :=
    { F := G
      β := β / 2
      β_pos := by positivity
      β_le := by linarith
      K_one := hK
      δ_pos := hδ
      smooth := fun i => (facts i).2.1
      inverse := fun i => (facts i).2.2.1
      zero := fun i => (facts i).2.2.2.1
      norm := fun i => by rw [hD i]; exact hn i
      norm_inv := fun i => by rw [hI i]; exact hi i
      fast := fun i u => by rw [hD i]; exact hu i u
      slow := fun i v => by rw [hD i]; exact hs i v
      lip := fun i => by rw [hD i]; exact (facts i).2.2.2.2.2.2.1
      lip_inv := fun i => by rw [hI i]; exact (facts i).2.2.2.2.2.2.2.1
      holder := fun i => (facts i).2.2.2.2.2.2.2.2.1 }
  exact ⟨S, ρ, rfl, hr, ht, fun i _ hp => (facts i).1 _ hp, hD, hI⟩

end SmoothDynamics.Pesin
