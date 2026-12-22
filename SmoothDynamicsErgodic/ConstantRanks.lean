/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamicsErgodic.ExactFlags

/-!
# Deterministic multiplicities of the real-indexed splitting

Intersect with a single regular set for the finite Oseledets filtration.
On this same set, both weak and strict growth sublevels can be identified
for every exponent and every regular splitting. Their dimension difference
counts the singular-value exponents with that value, including repetitions.
-/

@[expose] public section

open MeasureTheory Filter ErgodicTheory Module
open SmoothDynamics.QuotientFlags

namespace SmoothDynamics.ExactFlags

variable {X : Type} [MeasurableSpace X] {n : ℕ}
  {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}

private theorem count_jump (l : ℕ → ℝ) (d : ℕ) (a : ℝ) :
    ((Finset.range d).filter (fun j => l j ≤ a)).card -
      ((Finset.range d).filter (fun j => l j < a)).card =
      ((Finset.range d).filter (fun j => l j = a)).card := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.range d).filter (fun j => l j ≤ a)) (fun j => l j < a)
  simp only [Finset.filter_filter, not_lt, le_antisymm_iff.symm,
    and_iff_right_of_imp (fun h => LT.lt.le h)] at h
  omega

/-- A single list of length `n` counts all exponent multiplicities at once.
The unrestricted tail of `l` does not enter the count. -/
theorem ae_rank_counts (hT : Ergodic T μ) (A : X → Matrix (Fin n) (Fin n) ℝ)
    (hinv : ∀ x, (A x).det ≠ 0) (hm : Measurable A)
    (hi : IntegrableLogNorm A μ) (hi' : IntegrableLogNorm (fun x => (A x)⁻¹) μ) :
    ∃ l : ℕ → ℝ, ∀ᵐ x ∂μ, ∀ U, Regular T A x U → ∀ a,
      finrank ℝ (U a) = ((Finset.range n).filter (fun j => l j = a)).card := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨fun _ => 0, ae_of_all _ fun x U _ a => ?_⟩
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty]
    exact Module.finrank_zero_of_subsingleton
  let : NeZero n := ⟨hn⟩
  obtain ⟨l, _, _, V, _, h⟩ := oseledets_filtration_dims hT A hinv hm hi hi'
  refine ⟨l, ?_⟩
  filter_upwards [h] with x hx U hu a
  obtain ⟨h0, hlast, hstep, _, hlim, hdim⟩ := hx
  have hanti : Antitone (fun i => V i x) := (Fin.strictAnti_iff_succ_lt.mpr hstep).antitone
  have layer (v : EuclideanSpace ℝ (Fin n)) (hv : v ≠ 0) :
      ∃ j : Fin (numExp l n), lambdaBar A T x v = expEnum l n j ∧
        ∀ k, v ∈ V k x ↔ k ≤ j.castSucc := by
    have he : ∃ i : Fin (numExp l n), v ∈ V i.castSucc x ∧ v ∉ V i.succ x := by
      by_contra! hbad
      have hall : ∀ i, v ∈ V i x := by
        refine Fin.induction ?_ (fun i ih => hbad i ih)
        rw [h0]
        exact Submodule.mem_top
      exact hv (by simpa [hlast] using hall (Fin.last (numExp l n)))
    obtain ⟨j, hj, hj'⟩ := he
    refine ⟨j, (hlim j v hj hj').limsup_eq, fun k => ⟨?_, fun hk => hanti hk hj⟩⟩
    intro hmem
    by_contra! hk
    have hjk : j.succ ≤ k := by simpa only [Fin.le_def, Fin.lt_def, Fin.val_succ,
      Fin.val_castSucc, Nat.succ_le_iff] using hk
    exact hj' (hanti hjk hmem)
  by_cases ha : a ∈ Set.range (expEnum l n)
  · obtain ⟨i, rfl⟩ := ha
    have hweak : band U (Set.Iic (expEnum l n i)) = V i.castSucc x := by
      ext v
      rw [← hu.slow_eq, mem_lambdaSublevel hu.growth]
      by_cases hv : v = 0
      · simp [hv]
      obtain ⟨j, he, hmem⟩ := layer v hv
      rw [or_iff_right hv, he, hmem, (expEnum_strictAnti l n).le_iff_ge,
        Fin.castSucc_le_castSucc_iff]
    have hstrict : band U (Set.Iio (expEnum l n i)) = V i.succ x := by
      ext v
      rw [hu.strict_eq]
      by_cases hv : v = 0
      · simp [hv]
      obtain ⟨j, he, hmem⟩ := layer v hv
      rw [or_iff_right hv, he, hmem, (expEnum_strictAnti l n).lt_iff_gt,
        Fin.succ_le_castSucc_iff]
    rw [← rank_step hu.indep, hweak, hstrict, hdim,
      finrank_Vsucc (Vx := fun k => V k x) hdim hlast i]
    exact count_jump l n _
  · have hbot : U a = ⊥ := by
      by_contra hne
      obtain ⟨v, hv, hv0⟩ := (U a).ne_bot_iff.mp hne
      obtain ⟨j, he, _⟩ := layer v hv0
      exact ha ⟨j, he.symm.trans (hu.rate a v hv hv0)⟩
    rw [hbot, finrank_bot, eq_comm, Finset.card_filter_eq_zero_iff]
    intro j hj he
    obtain ⟨i, hi⟩ := exists_expEnum_eq l (Finset.mem_range.mp hj)
    exact ha ⟨i, hi.trans he⟩

/-- All regular splittings have the same multiplicity function almost everywhere.
The exceptional set is independent of the real threshold and of the splitting. -/
theorem ae_ranks (hT : Ergodic T μ) (A : X → Matrix (Fin n) (Fin n) ℝ)
    (hinv : ∀ x, (A x).det ≠ 0) (hm : Measurable A)
    (hi : IntegrableLogNorm A μ) (hi' : IntegrableLogNorm (fun x => (A x)⁻¹) μ) :
    ∃ m : ℝ → ℕ, ∀ᵐ x ∂μ, ∀ U, Regular T A x U → ∀ i, finrank ℝ (U i) = m i := by
  obtain ⟨l, h⟩ := ae_rank_counts hT A hinv hm hi hi'
  exact ⟨fun a => ((Finset.range n).filter (fun j => l j = a)).card, h⟩

end SmoothDynamics.ExactFlags
