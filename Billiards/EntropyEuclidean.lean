module

public import Billiards.EntropyGrowth

/-! # Separation in the Euclidean product metric

Lean places the maximum metric on products. The paper uses the square
root of the sum of squared distances. We transfer the estimates to that
distance and verify that a largest separated family exists.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

variable {E : Type*} [MetricSpace E] {F : E × E → E × E} {K : Set (E × E)}
  {n b : ℕ} {ε : ℝ}

def phaseDistance (x y : E × E) : ℝ :=
  Real.sqrt (dist x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2)

theorem phaseDistance_le (x y : E × E) : phaseDistance x y ≤ 2 * dist x y := by
  have hl : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hr : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  rw [phaseDistance, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [pow_le_pow_left₀ dist_nonneg hl 2, pow_le_pow_left₀ dist_nonneg hr 2,
    sq_nonneg (dist x y)]

def EuclideanSeparated (F : E × E → E × E) (ε : ℝ) (n : ℕ) (s : Set (E × E)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ i < n, ε ≤ phaseDistance (F^[i] x) (F^[i] y)

theorem EuclideanSeparated.finite {s : Set (E × E)} (sep : EuclideanSeparated F ε n s)
    (hs : s ⊆ K) (H : HasRecords F K (ε / 2) n b) : s.Finite := by
  obtain ⟨tag, close⟩ := H
  let f : s → Fin b := fun x => tag ⟨x.val, hs x.property⟩
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    by_contra hne
    obtain ⟨i, hi, he⟩ := sep x.val x.property y.val y.property hne
    have bound := close ⟨x.val, hs x.property⟩ ⟨y.val, hs y.property⟩ h i hi
    linarith [he.trans (phaseDistance_le _ _)]
  exact Set.finite_coe_iff.mp (Finite.of_injective f inj)

theorem EuclideanSeparated.separated {s : Finset (E × E)}
    (sep : EuclideanSeparated F ε n s) : Separated F (ε / 2) n s := by
  intro x hx y hy hne
  obtain ⟨i, hi, he⟩ := sep x hx y hy hne
  exact ⟨i, hi, by linarith [he.trans (phaseDistance_le _ _)]⟩

def sizes (F : E × E → E × E) (K : Set (E × E)) (ε : ℝ) (n : ℕ) : Set ℕ :=
  {k | ∃ s : Finset (E × E), (↑s : Set (E × E)) ⊆ K ∧
    EuclideanSeparated F ε n s ∧ s.card = k}

/-- The largest cardinality of an (n,ε)-separated family. -/
def sepNumber (F : E × E → E × E) (K : Set (E × E)) (ε : ℝ) (n : ℕ) : ℕ :=
  sSup (sizes F K ε n)

theorem HasRecords.largest (H : HasRecords F K (ε / 2) n b) :
    IsGreatest (sizes F K ε n) (sepNumber F K ε n) := by
  have nonempty : (sizes F K ε n).Nonempty :=
    ⟨0, ∅, by simp, by simp [EuclideanSeparated], rfl⟩
  have bdd : BddAbove (sizes F K ε n) := by
    refine ⟨b, ?_⟩
    rintro k ⟨s, hs, h, rfl⟩
    exact H.card_le hs h.separated
  exact ⟨Nat.sSup_mem nonempty bdd, fun _ h => le_csSup bdd h⟩

theorem CubeBound.at_length (H : CubeBound F K) (hε : 0 < ε) (hn : 0 < n) :
    ∃ b, HasRecords F K (ε / 2) n b := by
  obtain ⟨B, _, h⟩ := H (ε / 2) (by positivity)
  obtain ⟨m, hm, hmn, _⟩ := cube_round hn
  exact ⟨B^m, (h m hm).truncate hmn⟩

theorem CubeBound.euclidean_log (H : CubeBound F K) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      Real.log (sepNumber F K ε n : ℝ) ≤ C * (n : ℝ) ^ (1 / 3 : ℝ) := by
  obtain ⟨C, hC, bound⟩ := H.separated_log (by positivity : 0 < ε / 2)
  refine ⟨C, hC, ?_⟩
  intro n hn
  obtain ⟨b, records⟩ := H.at_length hε hn
  obtain ⟨s, hs, sep, eq⟩ := records.largest.1
  rw [← eq]
  exact bound n hn s hs sep.separated

/-- The supremum defining the separation number is attained. Every
separated set, even without a finiteness hypothesis, is finite and
bounded by this number. -/
theorem CubeBound.separation_number (H : CubeBound F K) (hε : 0 < ε) (hn : 0 < n) :
    (∃ s : Set (E × E), s ⊆ K ∧ EuclideanSeparated F ε n s ∧ s.Finite ∧
      s.ncard = sepNumber F K ε n) ∧
    ∀ s : Set (E × E), s ⊆ K → EuclideanSeparated F ε n s →
      s.Finite ∧ s.ncard ≤ sepNumber F K ε n := by
  obtain ⟨_, records⟩ := H.at_length hε hn
  obtain ⟨s, hs, hsep, hcard⟩ := records.largest.1
  refine ⟨⟨s, hs, hsep, s.finite_toSet, by rwa [Set.ncard_coe_finset]⟩, ?_⟩
  intro t ht sep
  have hf := sep.finite ht records
  refine ⟨hf, records.largest.2 ⟨hf.toFinset, ?_, ?_, ?_⟩⟩
  · simpa only [Set.Finite.coe_toFinset] using ht
  · simpa only [Set.Finite.coe_toFinset] using sep
  · exact (Set.ncard_eq_toFinset_card t hf).symm

end Billiards.Entropy
