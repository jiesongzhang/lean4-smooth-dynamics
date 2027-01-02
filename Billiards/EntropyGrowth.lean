module

public import Mathlib

@[expose] public section

/-! # Subexponential orbit records and topological entropy -/

namespace Billiards.Entropy

open Dynamics
open scoped Uniformity SetRel Topology

variable {X : Type*} [MetricSpace X] {T : X → X} {S : Set X}
  {ε : ℝ} {n b : ℕ}

/-- Points with the same record have close orbit segments in the maximum metric. -/
def HasRecords (T : X → X) (S : Set X) (ε : ℝ) (n b : ℕ) : Prop :=
  ∃ tag : S → Fin b, ∀ x y : S, tag x = tag y →
    ∀ i < n, dist (T^[i] x.val) (T^[i] y.val) < ε

/-- B^m records at cubic lengths suffice, by truncating strings. -/
def CubeBound (T : X → X) (S : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, 1 ≤ B ∧
    ∀ m : ℕ, 0 < m → HasRecords T S ε (m ^ 3) (B ^ m)

/-- Pass from a concrete finite type of records to a numerical upper bound. -/
theorem hasRecords_of_fintype {R : Type*} [Fintype R] (tag : S → R)
    (hcard : Fintype.card R ≤ b)
    (close : ∀ x y : S, tag x = tag y →
      ∀ i < n, dist (T^[i] x.val) (T^[i] y.val) < ε) :
    HasRecords T S ε n b := by
  let inc : R ↪ Fin b := (Fintype.equivFin R).toEmbedding.trans (Fin.castLEEmb hcard)
  exact ⟨fun x => inc (tag x), fun x y h => close x y (inc.injective h)⟩

theorem HasRecords.truncate (H : HasRecords T S ε n b) {k : ℕ} (hk : k ≤ n) :
    HasRecords T S ε k b := by
  obtain ⟨tag, h⟩ := H
  exact ⟨tag, fun x y e i hi => h x y e i (hi.trans_le hk)⟩

/-- Approximate each point in the closure for the finite time under consideration. -/
theorem HasRecords.on_closure (H : HasRecords T S ε n b)
    (hT : ContinuousOn T (closure S)) (inv : Set.MapsTo T S S) (hε : 0 < ε) :
    HasRecords T (closure S) (3 * ε) n b := by
  have approx : ∀ x : closure S, ∃ y : S, ∀ i < n,
      dist (T^[i] y.val) (T^[i] x.val) < ε := by
    intro x
    have : (𝓝[S] x.val).NeBot := mem_closure_iff_nhdsWithin_neBot.mp x.property
    have nearby : ∀ᶠ y in 𝓝[S] x.val,
        ∀ j : Fin n, dist (T^[j.val] y) (T^[j.val] x.val) < ε := by
      apply Filter.eventually_all.mpr
      intro j
      have hc := (hT.iterate (inv.closure_of_continuousOn hT) j.val x.val x.property).mono
        (show S ⊆ closure S from subset_closure)
      exact hc.preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ hε)
    obtain ⟨y, ys, hy⟩ := (eventually_mem_nhdsWithin.and nearby).exists
    exact ⟨⟨y, ys⟩, fun i hi => hy ⟨i, hi⟩⟩
  choose a ha using approx
  obtain ⟨tag, h⟩ := H
  refine ⟨fun x => tag (a x), ?_⟩
  intro x y hxy i hi
  have h₁ := ha x i hi
  have h₂ := h (a x) (a y) hxy i hi
  have h₃ := ha y i hi
  rw [dist_comm] at h₁
  apply lt_of_le_of_lt (dist_triangle _ (T^[i] (a x).val) _)
  have h₄ := dist_triangle (T^[i] (a x).val) (T^[i] (a y).val) (T^[i] y.val)
  linarith

theorem CubeBound.on_closure (H : CubeBound T S)
    (hT : ContinuousOn T (closure S)) (inv : Set.MapsTo T S S) :
    CubeBound T (closure S) := by
  intro ε hε
  obtain ⟨B, hB, records⟩ := H (ε / 3) (by positivity)
  refine ⟨B, hB, fun m hm => ?_⟩
  have h := (records m hm).on_closure hT inv (by positivity)
  rwa [show 3 * (ε / 3) = ε by ring] at h

/-- Separation at at least one time before n. -/
def Separated (T : X → X) (ε : ℝ) (n : ℕ) (s : Finset X) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ i < n, ε ≤ dist (T^[i] x) (T^[i] y)

theorem HasRecords.card_le (H : HasRecords T S ε n b) {s : Finset X}
    (hs : (↑s : Set X) ⊆ S) (sep : Separated T ε n s) : s.card ≤ b := by
  obtain ⟨tag, close⟩ := H
  let f : ↥s → Fin b := fun x => tag ⟨x.val, hs x.property⟩
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    by_contra hxy
    obtain ⟨i, hi, lower⟩ := sep x.val x.property y.val y.property hxy
    exact (not_lt_of_ge lower)
      (close ⟨x.val, hs x.property⟩ ⟨y.val, hs y.property⟩ h i hi)
  simpa using Fintype.card_le_of_injective f hinj

/-- Rounding up to the next cubic length costs at most a factor two in the exponent. -/
theorem cube_round {n : ℕ} (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ n ≤ m ^ 3 ∧ (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
  let r := (n : ℝ) ^ (1 / 3 : ℝ)
  have one : 1 ≤ r :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n from hn)) (by norm_num)
  have hr : 0 ≤ r := by linarith
  have cube : r ^ 3 = (n : ℝ) := by
    simpa [r, one_div] using
      Real.rpow_inv_natCast_pow (x := (n : ℝ)) (n := 3) (by positivity) (by decide)
  have lo := Nat.le_ceil r
  have hi := Nat.ceil_lt_add_one hr
  refine ⟨⌈r⌉₊, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < ⌈r⌉₊ := by linarith
    exact_mod_cast this
  · have : (n : ℝ) ≤ (⌈r⌉₊ : ℝ) ^ 3 := by
      rw [← cube]
      exact pow_le_pow_left₀ hr lo 3
    exact_mod_cast this
  · change (⌈r⌉₊ : ℝ) ≤ 2 * r
    linarith

theorem log_of_card_le_pow {a B m : ℕ} (ha : 0 < a) (h : a ≤ B ^ m) :
    Real.log (a : ℝ) ≤ (m : ℝ) * Real.log (B : ℝ) := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

/-- The quantitative bound of §6, for every finite separated family. -/
theorem CubeBound.separated_log (H : CubeBound T S) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ s : Finset X,
      (↑s : Set X) ⊆ S → Separated T ε n s →
        Real.log (s.card : ℝ) ≤ C * (n : ℝ) ^ (1 / 3 : ℝ) := by
  obtain ⟨B, hB, records⟩ := H ε hε
  have hlog : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  refine ⟨2 * Real.log B, by positivity, ?_⟩
  intro n hn s hs sep
  rcases Nat.eq_zero_or_pos s.card with hz | hp
  · rw [hz, Nat.cast_zero, Real.log_zero]
    positivity
  obtain ⟨m, hm, hnm, hmn⟩ := cube_round hn
  have bound := ((records m hm).truncate hnm).card_le hs sep
  apply (log_of_card_le_pow hp bound).trans
  calc
    _ ≤ (2 * (n : ℝ) ^ (1 / 3 : ℝ)) * Real.log B :=
      mul_le_mul_of_nonneg_right hmn hlog
    _ = _ := by ring

/-- Pick one orbit for each occupied record. -/
theorem HasRecords.cover (H : HasRecords T S ε n b) (hne : S.Nonempty)
    {U : SetRel X X} (hU : ∀ ⦃x y⦄, dist x y < ε → (x, y) ∈ U) :
    ∃ s : Finset X, s.card ≤ b ∧ IsDynCoverOf T S U n (↑s : Set X) := by
  classical
  obtain ⟨tag, close⟩ := H
  have rep : ∀ i : Fin b, ∃ y : S, ∀ x : S, tag x = i → tag y = i := by
    intro i
    by_cases h : ∃ y : S, tag y = i
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ _ => hy⟩
    · obtain ⟨x, hx⟩ := hne
      exact ⟨⟨x, hx⟩, fun z hz => (h ⟨z, hz⟩).elim⟩
  choose c hc using rep
  refine ⟨Finset.univ.image (fun i => (c i).val), ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · intro x hx
    let a : S := ⟨x, hx⟩
    refine ⟨(c (tag a)).val, Finset.mem_image.mpr ⟨tag a, Finset.mem_univ _, rfl⟩, ?_⟩
    exact mem_dynEntourage.mpr (fun i hi => hU (close a (c (tag a))
      (hc (tag a) a rfl).symm i hi))

omit [MetricSpace X] in
private theorem entropy_log_bound {U : SetRel X X} [U.IsSymm]
    (hS : Set.MapsTo T S S) (hne : S.Nonempty) (hn : 0 < n)
    {s : Finset X} (h : IsDynCoverOf T S U n (↑s : Set X)) :
    coverEntropyEntourage T S (U ○ U) ≤
      ((Real.log (s.card : ℝ) / (n : ℝ) : ℝ) : EReal) := by
  have hp : 0 < s.card := Finset.card_pos.mpr (h.nonempty hne)
  have h' := h.coverEntropyEntourage_le_log_card_div hS hn.ne'
  rw [ENNReal.log_pos_real (by positivity) (by simp), ENNReal.toReal_natCast] at h'
  exact h'

theorem choose_cube_length (B : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) * Real.log B / (↑(m ^ 3 : ℕ) : ℝ) < r := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (Real.log B / r))
  have hm₁ : (1 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hm₂ : (0 : ℝ) < m := by linarith
  have hlog : Real.log B < (m : ℝ) * r :=
    (div_lt_iff₀ hr).mp ((le_max_right _ _).trans_lt hm)
  refine ⟨m, by exact_mod_cast hm₂, ?_⟩
  rw [Nat.cast_pow, div_lt_iff₀ (by positivity : 0 < (m : ℝ) ^ 3)]
  calc
    _ < (m : ℝ) * (m * r) := mul_lt_mul_of_pos_left hlog hm₂
    _ = r * (m : ℝ) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm₁.le (by decide)) hr.le

/-- A single sufficiently economical record length suffices for each
resolution and each positive candidate entropy. -/
def SmallRates (T : X → X) (S : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, 0 < r →
    ∃ n b : ℕ, 0 < n ∧ HasRecords T S ε n b ∧ Real.log (b : ℝ) / (n : ℝ) < r

open UniformSpace in
/-- Zero entropy in Mathlib's definition. Use one finite-time bound for each
positive candidate lower bound, avoiding all interchange of limits. -/
theorem SmallRates.zero_entropy (H : SmallRates T S)
    (hne : S.Nonempty) (hS : Set.MapsTo T S S) : coverEntropy T S = 0 := by
  apply le_antisymm _ (coverEntropy_nonneg T hne)
  unfold coverEntropy
  apply iSup₂_le
  intro U hU
  obtain ⟨V, hV, hsymm, hsub⟩ := comp_symm_mem_uniformity_sets hU
  apply (coverEntropyEntourage_antitone T S hsub).trans
  obtain ⟨ε, hε, inside⟩ := Metric.mem_uniformity_dist.mp hV
  by_contra! hpos
  obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real hpos
  obtain ⟨n, b, hn, Hrec, small⟩ := H ε hε r (EReal.coe_pos.mp hr)
  obtain ⟨s, hs, cover⟩ := Hrec.cover hne inside
  have hp : 0 < s.card := Finset.card_pos.mpr (cover.nonempty hne)
  have hlog := entropy_log_bound hS hne hn cover
  have hlt := EReal.coe_lt_coe_iff.mp (hr'.trans_le hlog)
  have sle : Real.log (s.card : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hs)
  exact (not_lt_of_ge (div_le_div_of_nonneg_right sle (by positivity : (0 : ℝ) ≤ n)))
    (small.trans hlt)

theorem CubeBound.small_rates (H : CubeBound T S) : SmallRates T S := by
  intro ε hε r hr
  obtain ⟨B, _, records⟩ := H ε hε
  obtain ⟨m, hm, small⟩ := choose_cube_length B hr
  refine ⟨m^3, B^m, pow_pos hm 3, records m hm, ?_⟩
  rw [Nat.cast_pow B m, Real.log_pow]
  exact small

theorem CubeBound.zero_entropy (H : CubeBound T S)
    (hne : S.Nonempty) (hS : Set.MapsTo T S S) : coverEntropy T S = 0 :=
  H.small_rates.zero_entropy hne hS

end Billiards.Entropy
