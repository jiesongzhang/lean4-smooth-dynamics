import LedrappierYoung.SpectralFormula

/-!
# Interlacing positive cutoffs

Adapt the finite-spectrum construction in `SpectralCuts`: when zero occurs,
the last cutoff lies strictly between zero and the smallest positive
exponent. A second margin above this cutoff is reserved for the fast
error term in the neutral chart.
-/

namespace LedrappierYoung

/-- The index of a spectral block starts at zero, while the corresponding
flag level starts at one. The first cutoff also controls the ambient rate. -/
structure NeutralCuts {k : ℕ} (lam : Fin k → ℝ) (q : ℕ)
    (τ χ f : ℕ → ℝ) (idx : ℕ → Fin k) (L : ℝ) : Prop where
  count : 1 ≤ q
  top : L ≤ τ 0
  indices : ∀ i, i < q → (idx i).val = i
  rates : ∀ i, i < q → χ (i + 1) = lam (idx i)
  positives : ∀ j : Fin k, 0 < lam j ↔ j.val < q
  gap : ∀ i, i < q → max 0 (τ (i + 1)) < χ (i + 1)
  above : ∀ i, i < q → χ (i + 1) < τ i
  margin : ∀ i, i < q → τ i < f i
  faster : ∀ i, i < q → ∀ j < idx i, f i < lam j
  slower : ∀ i, i < q → ∀ j > idx i, lam j < τ (i + 1)
  last : 0 < τ q

/-- Use the actual last positive rate as the upper endpoint of the last gap. -/
theorem neutral_cuts {k : ℕ} {lam : Fin k → ℝ} (h : StrictAnti lam)
    (hp : ∃ i, 0 < lam i) (hz : ∃ i, lam i = 0) (L : ℝ) :
    ∃ q τ χ f idx, NeutralCuts lam q τ χ f idx L := by
  classical
  let s := Finset.univ.filter fun j => 0 < lam j
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hp
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let a := s.max' hs
  let q := a.val + 1
  have hpos (j : Fin k) : 0 < lam j ↔ j.val < q := by
    change 0 < lam j ↔ j.val < a.val + 1
    rw [Nat.lt_succ_iff, ← Fin.le_def]
    refine ⟨fun hj => s.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩), ?_⟩
    exact fun hj => lt_of_lt_of_le (Finset.mem_filter.mp (s.max'_mem hs)).2 (h.antitone hj)
  let idx (i : ℕ) : Fin k := if hi : i < k then ⟨i, hi⟩ else a
  have hidx (i : ℕ) (hi : i < q) : (idx i).val = i := by
    simp only [idx, dite_eq_left (hi.trans_le (Nat.succ_le_of_lt a.isLt))]
  have hχ (i : ℕ) (hi : i < q) : 0 < lam (idx i) :=
    (hpos _).mpr (by rwa [hidx i hi])
  choose b ξ ν _ hband hlow hhigh using fun i =>
    slower_interval (i := idx i) (fun j hj => h hj)
  let τ : ℕ → ℝ
    | 0 => max L (lam (idx 0) + 1)
    | i + 1 => ν i
  have hslow (i : ℕ) (j : Fin k) (hj : j > idx i) : lam j < τ (i + 1) := by
    change lam j < ν i
    linarith only [hlow i, (hband i j (Finset.mem_Ioi.mpr hj)).2]
  have hgap (i : ℕ) (hi : i < q) : max 0 (τ (i + 1)) < lam (idx i) := by
    exact max_lt (hχ i hi) (hhigh i)
  have hprev (i : ℕ) (hi : i < q) (j : Fin k) (hj : j < idx i) : τ i < lam j := by
    have hj' := Fin.lt_def.mp hj
    rw [hidx i hi] at hj'
    cases i with
    | zero => exact (Nat.not_lt_zero _ hj').elim
    | succ i =>
      have hi' := Nat.lt_of_succ_lt hi
      refine (max_lt_iff.mp (hgap i hi')).2.trans_le (h.antitone ?_)
      rw [Fin.le_def, hidx i hi']
      exact Nat.le_of_lt_succ hj'
  have hfast (i : ℕ) : ∃ f : ℝ, i < q → τ i < f ∧ ∀ j < idx i, f < lam j := by
    by_cases hi : i < q
    · obtain ⟨c, σ, l, _, hc, hl, ht⟩ := faster_interval (hprev i hi)
      exact ⟨l, fun _ => ⟨ht, fun j hj => by
        linarith only [hl, (hc j (Finset.mem_Iio.mpr hj)).1]⟩⟩
    · exact ⟨0, fun h' => (hi h').elim⟩
  choose f hf using hfast
  refine ⟨q, τ, fun n => lam (idx (n - 1)), f, idx, Nat.succ_pos _, le_max_left _ _, hidx,
    fun _ _ => rfl, hpos, hgap, ?_, fun i hi => (hf i hi).1, fun i hi => (hf i hi).2,
    fun i _ => hslow i, ?_⟩
  · intro i hi
    change lam (idx i) < τ i
    cases i with
    | zero => exact (lt_add_one _).trans_le (le_max_right _ _)
    | succ i =>
      apply hslow
      apply Fin.lt_def.mpr
      rw [hidx i (Nat.lt_of_succ_lt hi), hidx _ hi]
      exact Nat.lt_succ_self _
  · obtain ⟨z, hz⟩ := hz
    have ha : a.val < q := Nat.lt_succ_self _
    have hlt : idx a.val < z := lt_of_not_ge fun he =>
      (hz.trans_lt (hχ a.val ha)).not_ge (h.antitone he)
    exact hz.symm.trans_lt (hslow a.val z hlt)

variable {k q : ℕ} {lam : Fin k → ℝ} {τ χ t : ℕ → ℝ} {idx : ℕ → Fin k}

theorem NeutralCuts.center_margin {ℓ : ℝ} (H : NeutralCuts lam q τ χ t idx ℓ)
    (h : StrictAnti lam) {z : Fin k} (hz : lam z = 0) :
    ∃ f : ℝ, τ q < f ∧ ∀ j < z, f < lam j := by
  obtain ⟨i, hi⟩ : ∃ i, i + 1 = q := ⟨q - 1, by have := H.count; omega⟩
  have hi' : i < q := by omega
  have hlast := (max_lt_iff.mp (H.gap i hi')).2
  rw [H.rates i hi', hi] at hlast
  obtain ⟨f, hf, h'⟩ := exists_between hlast
  refine ⟨f, hf, fun j hj => h'.trans_le (h.antitone ?_)⟩
  have : j.val < q := (H.positives j).mp (hz.symm.trans_lt (h hj))
  rw [Fin.le_def, H.indices i hi']
  omega

theorem NeutralCuts.sum_positive {ℓ : ℝ} (H : NeutralCuts lam q τ χ t idx ℓ)
    {g : ℕ → ℝ} {h : Fin k → ℝ} (he : ∀ i, i < q → g i = h (idx i)) :
    ∑ i ∈ Finset.range q, g i = ∑ j : Fin k with 0 < lam j, h j := by
  apply Finset.sum_bij (fun i _ => idx i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.positives _).mpr
      ((H.indices _ (Finset.mem_range.mp hi)).trans_lt (Finset.mem_range.mp hi))⟩
  · intro i hi j hj hij
    rw [← H.indices i (Finset.mem_range.mp hi), ← H.indices j (Finset.mem_range.mp hj), hij]
  · intro j hj
    have h := (H.positives j).mp (Finset.mem_filter.mp hj).2
    exact ⟨j.val, Finset.mem_range.mpr h, Fin.ext (H.indices _ h)⟩
  · exact fun i hi => he i (Finset.mem_range.mp hi)
theorem NeutralCuts.clearance_rate {ℓ : ℝ} (H : NeutralCuts lam q τ χ t idx ℓ) :
    ∃ β : ℝ, 0 < β ∧ ∀ i, i < q → β < χ (i+1) := by
  let S := Finset.range q
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun i => χ (i+1))
    (Finset.nonempty_range_iff.mpr (ne_of_gt H.count))
  have hpos := (max_lt_iff.mp (H.gap _ (Finset.mem_range.mp hi))).1
  exact ⟨_, half_pos hpos, fun j hj =>
    (half_lt_self hpos).trans_le (hmin _ (Finset.mem_range.mpr hj))⟩

end LedrappierYoung
