import PesinBridge.GapSequence

/-!
# Uniform multiplicity from terminal Euclidean separation

Translate and rescale the terminal centers at a common point of the
patches. They fit into a fixed compact ball and each ball of a finite
half-unit cover can contain at most one of them.
-/

open Set Metric
open scoped Classical
open RenormalisationCLT.Pesin.Maldonado

namespace SmoothDynamics.Pesin

/-- A scale-independent packing bound for a finite indexed family of
separated points. The set of indices need not be the entire index type. -/
theorem exists_terminal_packing_bound (k : ℕ) (L : ℝ) :
    ∃ m : ℕ, ∀ {ι : Type*} (s : Finset ι) (z : ι → Eu k) (center : Eu k)
      (r : ℝ), 0 < r → (∀ i ∈ s, dist (z i) center ≤ L * r) →
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → r < dist (z i) (z j)) → s.card ≤ m := by
  obtain ⟨B, _, hB, hcover⟩ := (isCompact_closedBall (0 : Eu k) L).finite_cover_balls
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨hB.toFinset.card, ?_⟩
  intro ι s z center r hr hball hsep
  let w (i : s) := r⁻¹ • (z i - center)
  have hnear (i : s) : ∃ b : hB.toFinset, dist (w i) b < 1 / 2 := by
    have hw : w i ∈ closedBall (0 : Eu k) L := by
      unfold w
      rw [mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hr).le, ← dist_eq_norm, inv_mul_le_iff₀ hr, mul_comm r]
      exact hball i i.property
    obtain ⟨b, hb, hdist⟩ := mem_iUnion₂.mp (hcover hw)
    exact ⟨⟨b, hB.mem_toFinset.mpr hb⟩, mem_ball.mp hdist⟩
  choose b hb using hnear
  refine Finset.card_le_card_of_injective (f := b) ?_
  intro i j h
  by_contra hne
  have hfar : 1 < dist (w i) (w j) := by
    unfold w
    rw [dist_smul₀, dist_sub_right, Real.norm_of_nonneg (inv_pos.mpr hr).le,
      lt_inv_mul_iff₀ hr, mul_one]
    exact hsep i i.property j j.property (fun hij => hne (Subtype.ext hij))
  have hi := hb i
  rw [h] at hi
  have htri := dist_triangle_right (w i) (w j) (b j)
  linarith only [hfar, htri, hi, hb j]

/-- Only patches that intersect need to have separated, nearby centers.
The patches themselves may live in an arbitrary set without a metric. -/
theorem exists_multiplicity_bound (k : ℕ) (L : ℝ) :
    ∃ m : ℕ, ∀ {Y : Type} (N : ℕ) (W : Fin N → Set Y) (z : Fin N → Eu k) (r : ℝ),
      0 < r → (∀ i j, i ≠ j → (W i ∩ W j).Nonempty →
        r < dist (z i) (z j) ∧ dist (z i) (z j) ≤ L * r) →
      ∀ x, {i ∈ (Finset.univ : Finset (Fin N)) | x ∈ W i}.card ≤ m := by
  obtain ⟨m, hpack⟩ := exists_terminal_packing_bound k (max 0 L)
  refine ⟨m, ?_⟩
  intro Y N W z r hr hpair x
  let s := {i ∈ (Finset.univ : Finset (Fin N)) | x ∈ W i}
  have hx (i : Fin N) (hi : i ∈ s) : x ∈ W i := (Finset.mem_filter.mp hi).2
  rcases s.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · change s.card ≤ m
    simp [h]
  refine hpack s z (z i) r hr ?_ ?_
  · intro j hj
    by_cases he : j = i
    · rw [he, dist_self]
      exact mul_nonneg (le_max_left _ _) hr.le
    · exact (hpair j i he ⟨x, hx j hj, hx i hi⟩).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le)
  · exact fun j hj l hl hne => (hpair j l hne ⟨x, hx j hj, hx l hl⟩).1

end SmoothDynamics.Pesin
