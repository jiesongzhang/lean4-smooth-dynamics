import InvariantGraphs.Spectrum

/-!
# A one-sided entropy-to-dimension estimate for a finite flag

Step `i < q` adds the exponent `χ i`, taking the partial entropy from `h i`
to `h (i+1)`. The base and graph use a common list of exponents. Multiplicity
zero is allowed, e.g. for an exponent absent from the base. The cutoff `b`
need not itself be an exponent.

The finite estimate only uses the graph entropy bound on steps faster than
`b` and comparison of the partial entropies. No intermediate dimension or
Ledrappier–Young equality enters `weakFlag_gain`.
-/

namespace InvariantGraphs

open Finset

/-- The entropy increments through step `n - 1`, weighted by inverse rates. -/
noncomputable def flagSum (χ h : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (h (i+1) - h i) / χ i

variable {χ h H : ℕ → ℝ} {q k : ℕ} {b : ℝ}

/-- Add back the outstanding entropy deficit at the last inverse rate.
At the terminal flag the correction vanishes. -/
private noncomputable def compensation (χ h H : ℕ → ℝ) (n : ℕ) : ℝ :=
  flagSum χ H n - flagSum χ h n + (h n - H n) / χ (n-1)

private theorem compensation_succ (i : ℕ) :
    compensation χ h H (i+1) = compensation χ h H i +
      (1 / χ i - 1 / χ (i-1)) * (h i - H i) := by
  unfold compensation flagSum
  rw [sum_range_succ, sum_range_succ, Nat.add_sub_cancel]
  simp only [div_eq_mul_inv]
  ring

private theorem compensation_mono (hχ : ∀ i < q, 0 < χ i)
    (hdec : ∀ i j, i < j → j < q → χ j ≤ χ i)
    (hcmp : ∀ i ≤ q, H i ≤ h i) {i j : ℕ} (hij : i ≤ j) (hjq : j ≤ q) :
    compensation χ h H i ≤ compensation χ h H j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine (ih (by omega)).trans ?_
    rw [compensation_succ]
    apply le_add_of_nonneg_right
    apply mul_nonneg _ (sub_nonneg.mpr (hcmp j (by omega)))
    by_cases hj : j = 0
    · simp [hj]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (hχ j hjq)
      (hdec (j-1) j (by omega) hjq))

/-- The deficit cannot shrink as long as all intervening rates exceed `b`. -/
private theorem loss_persists
    (hinc : ∀ i < q, b < χ i → H (i+1) - H i ≤ h (i+1) - h i)
    (i : ℕ) (hki : k+1 ≤ i) (hiq : i ≤ q)
    (hfast : ∀ j, k < j → j < i → b < χ j) :
    h (k+1) - H (k+1) ≤ h i - H i := by
  induction i, hki using Nat.le_induction with
  | base => exact le_rfl
  | succ i hki ih =>
    refine (ih (by omega) (fun j hj hj' => hfast j hj (by omega))).trans ?_
    linarith only [hinc i hiq (hfast i hki (by omega))]

/-- A positive deficit at the selected rate forces a positive cutoff and a
quantitative gain in weighted entropy. Even weakly decreasing rates suffice. -/
theorem weakFlag_gain (hχ : ∀ i < q, 0 < χ i)
    (hdec : ∀ i j, i < j → j < q → χ j ≤ χ i)
    (h0 : h 0 = 0) (h0' : H 0 = 0) (hend : h q = H q)
    (hcmp : ∀ i ≤ q, H i ≤ h i)
    (hinc : ∀ i < q, b < χ i → H (i+1) - H i ≤ h (i+1) - h i)
    (hk : k < q) (hgap : b < χ k) (hloss : 0 < h (k+1) - H (k+1)) :
    0 < b ∧ (1 / b - 1 / χ k) * (h (k+1) - H (k+1)) ≤
      flagSum χ H q - flagSum χ h q := by
  classical
  -- The terminal deficit is zero, so some subsequent rate must be slow.
  have hex : ∃ j, k ≤ j ∧ j < q ∧ χ j ≤ b := by
    by_contra hn
    have hfast (j : ℕ) (hj : k < j) (hjq : j < q) : b < χ j :=
      lt_of_not_ge fun he => hn ⟨j, hj.le, hjq, he⟩
    have hlast := loss_persists hinc q hk le_rfl hfast
    linarith only [hlast, hloss, hend]
  let r := Nat.find hex
  obtain ⟨hkr', hrq, hrb⟩ : k ≤ r ∧ r < q ∧ χ r ≤ b := Nat.find_spec hex
  have hkr : k < r := hkr'.lt_of_ne (fun e => hgap.not_ge (e.symm ▸ hrb))
  have hfast (j : ℕ) (hj : k < j) (hjr : j < r) : b < χ j :=
    lt_of_not_ge fun he => Nat.find_min hex hjr ⟨hj.le, hjr.trans hrq, he⟩
  -- Up to the first slow rate, each inverse-rate increment earns at least
  -- the original deficit times that increment.
  have hbound (i : ℕ) (hki : k ≤ i) (hir : i ≤ r) :
      (1 / χ i - 1 / χ k) * (h (k+1) - H (k+1)) ≤ compensation χ h H (i+1) := by
    induction i, hki using Nat.le_induction with
    | base =>
      have hp := compensation_mono hχ hdec hcmp (Nat.zero_le (k+1)) hk
      have hz : compensation χ h H 0 = 0 := by simp [compensation, flagSum, h0, h0']
      rw [hz] at hp
      simpa using hp
    | succ i hki ih =>
      rw [compensation_succ (i+1), Nat.add_sub_cancel]
      have hiq := hir.trans_lt hrq
      have hw := sub_nonneg.mpr (one_div_le_one_div_of_le (hχ (i+1) hiq)
        (hdec i (i+1) (by omega) hiq))
      have hp := loss_persists hinc (i+1) (Nat.succ_le_succ hki) hiq.le
        (fun j hj hj' => hfast j hj (hj'.trans_le hir))
      linarith only [ih (by omega), mul_le_mul_of_nonneg_left hp hw]
  refine ⟨(hχ r hrq).trans_le hrb, ?_⟩
  have hw := one_div_le_one_div_of_le (hχ r hrq) hrb
  have hfinal := compensation_mono hχ hdec hcmp (Nat.succ_le_of_lt hrq) le_rfl
  have heq : compensation χ h H q = flagSum χ H q - flagSum χ h q := by
    simp [compensation, hend]
  rw [← heq]
  refine le_trans ?_ ((hbound r hkr.le le_rfl).trans hfinal)
  exact mul_le_mul_of_nonneg_right (by linarith only [hw]) hloss.le

variable {m : ℕ → ℕ} {δ : ℕ → ℝ}

/-- A total entropy formula and one-sided capacities already force
saturation of every base step, including steps of multiplicity zero. -/
theorem weakFlag_baseSteps (h0 : h 0 = 0)
    (hcap : ∀ i < q, h (i+1) - h i ≤ χ i * (m i : ℝ))
    (htotal : h q = ∑ i ∈ range q, χ i * (m i : ℝ)) :
    ∀ i < q, h (i+1) - h i = χ i * (m i : ℝ) := by
  have he : ∑ i ∈ range q, (h (i+1) - h i) = ∑ i ∈ range q, χ i * (m i : ℝ) := by
    rw [sum_range_sub, h0, sub_zero, htotal]
  intro i hi
  exact (sum_eq_sum_iff_of_le (fun j hj => hcap j (mem_range.mp hj))).mp he i (mem_range.mpr hi)

/-- The base weighted sum is the total unstable multiplicity. -/
theorem flagSum_eq_multiplicity (hχ : ∀ i < q, 0 < χ i)
    (hbase : ∀ i < q, h (i+1) - h i = χ i * (m i : ℝ)) :
    flagSum χ h q = ∑ i ∈ range q, (m i : ℝ) := by
  apply sum_congr rfl
  intro i hi
  have hq := mem_range.mp hi
  exact (div_eq_iff (hχ i hq).ne').mpr ((hbase i hq).trans (mul_comm _ _))

/-- Only a one-sided dimension estimate is needed along the graph.
The right hand side telescopes without any equality for the graph steps. -/
theorem flagSum_le_dimension (hχ : ∀ i < q, 0 < χ i) (hδ0 : δ 0 = 0)
    (hstep : ∀ i < q, H (i+1) - H i ≤ χ i * (δ (i+1) - δ i)) :
    flagSum χ H q ≤ δ q := by
  calc
    flagSum χ H q ≤ ∑ i ∈ range q, (δ (i+1) - δ i) := by
      apply sum_le_sum
      intro i hi
      have hq := mem_range.mp hi
      exact (div_le_iff₀ (hχ i hq)).mpr ((hstep i hq).trans_eq (mul_comm _ _))
    _ = δ q := by rw [sum_range_sub, hδ0, sub_zero]

/-- Use base multiplicities as capacities for the graph only above the
vertical cutoff. No constraint on the slow graph steps is required here. -/
theorem weakFlag_multiplicity (hχ : ∀ i < q, 0 < χ i)
    (hdec : ∀ i j, i < j → j < q → χ j ≤ χ i)
    (h0 : h 0 = 0) (h0' : H 0 = 0) (hend : h q = H q)
    (hcmp : ∀ i ≤ q, H i ≤ h i)
    (hbase : ∀ i < q, h (i+1) - h i = χ i * (m i : ℝ))
    (hcap : ∀ i < q, b < χ i → H (i+1) - H i ≤ χ i * (m i : ℝ))
    (hk : k < q) (hgap : b < χ k) (hloss : 0 < h (k+1) - H (k+1)) :
    0 < b ∧ (∑ i ∈ range q, (m i : ℝ)) + (1 / b - 1 / χ k) * (h (k+1) - H (k+1))
      ≤ flagSum χ H q := by
  obtain ⟨hb, hg⟩ := weakFlag_gain hχ hdec h0 h0' hend hcmp
    (fun i hi hf => (hcap i hi hf).trans_eq (hbase i hi).symm) hk hgap hloss
  rw [flagSum_eq_multiplicity hχ hbase] at hg
  exact ⟨hb, by linarith only [hg]⟩

/-- Conditional dimension gain using the weak, one-sided graph estimate. -/
theorem weakFlag_dimension (hχ : ∀ i < q, 0 < χ i)
    (hdec : ∀ i j, i < j → j < q → χ j ≤ χ i)
    (h0 : h 0 = 0) (h0' : H 0 = 0) (hend : h q = H q)
    (hcmp : ∀ i ≤ q, H i ≤ h i)
    (hbase : ∀ i < q, h (i+1) - h i = χ i * (m i : ℝ))
    (hcap : ∀ i < q, b < χ i → H (i+1) - H i ≤ χ i * (m i : ℝ))
    (hδ0 : δ 0 = 0) (hstep : ∀ i < q, H (i+1) - H i ≤ χ i * (δ (i+1) - δ i))
    (hk : k < q) (hgap : b < χ k) (hloss : 0 < h (k+1) - H (k+1)) :
    0 < b ∧ (∑ i ∈ range q, (m i : ℝ)) + (1 / b - 1 / χ k) * (h (k+1) - H (k+1))
      ≤ δ q := by
  obtain ⟨hb, hg⟩ :=
    weakFlag_multiplicity hχ hdec h0 h0' hend hcmp hbase hcap hk hgap hloss
  exact ⟨hb, hg.trans (flagSum_le_dimension hχ hδ0 hstep)⟩

end InvariantGraphs
