module

public import InvariantGraphs.StepTransport
public import ErgodicTheory.Entropy.AbramovRokhlin

/-!
# Partial entropy under a general factor map

This is the entropy comparison in §3 of JZM 2612.0001. The upper and lower
partitions live on different probability spaces. There is no measurable
section assumption and the lower label need not generate upstairs.

For an upper observation P and an arbitrary lower observation Q, first
record the likely lower label and then reveal the Q-name. The cost still
needed to describe the P-name is at most the ordinary entropy difference
of the joint and pulled-back blocks. The proof passes to the block-length
limit, removes both cutoffs, and takes suprema over P and Q.
-/

@[expose] public section

open MeasureTheory MeasurableSpace Filter ErgodicTheory.Entropy
open InvariantGraphs.ConcreteEntropy
open scoped Topology

namespace InvariantGraphs

variable {X Y : Type} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : X → X} {S : Y → Y} {π : X → Y} {A : Label X} {B : Label Y} {a b : ℝ}
    {ι κ : Type} [Fintype ι] [Fintype κ]

namespace FactorComparison

/-- Recording the factor name leaves at most the difference of ordinary
block entropies. The lower label is pulled back only as a conditioning. -/
theorem block (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hπ : MeasurePreserving π μ ν) (h : Function.Semiconj π T S)
    (B : Label Y) (P : MeasurePartition μ ι) (Q : MeasurePartition ν κ) (n : ℕ) :
    condKsEntropySeq (B.pull π hπ.measurable).alg T P n ≤
      condKsEntropySeq B.alg S Q n +
        (ksEntropySeq T (joinPartition (Q.pulledBack hπ) P) n -
          ksEntropySeq T (Q.pulledBack hπ) n) := by
  let C := B.pull π hπ.measurable
  let R := Q.pulledBack hπ
  have hc : C.alg = B.alg.comap π := by rw [MeasurableSpace.comap_comp]; rfl
  have he : (ksJoin hT R n).cells = fun f => π ⁻¹' (ksJoin hS Q n).cells f := by
    funext f
    rw [ksJoin_cells, ksJoin_cells, MeasurePartition.pulledBack_cells,
      ksJoinCells_pulledBack h.comp_eq Q.cells n f]
  rw [condKsEntropySeq_def hT, condKsEntropySeq_def hS,
    ksEntropySeq_joinPartition_eq hT, add_sub_cancel_left]
  refine (reveal C.le (ksJoin hT P n) (ksJoin hT R n)).trans (add_le_add ?_ ?_)
  · rw [he, hc, condEntropy_comap_preimage_cross hπ B.le]
  · exact condEntropy_mono_of_le le_sup_left
      (sup_le (generatedSigmaAlgebra_le _) C.le) _

/-- Generation is used only in the base. A fixed number of extra steps
makes the per-symbol residual cost small. -/
theorem base_block (hS : MeasurePreserving S ν ν) (hb : ObservationData ν S B b)
    (Q : MeasurePartition ν κ) (k n : ℕ) :
    condKsEntropySeq B.alg S Q n ≤ ((n : ℝ) + k) * b +
      n * condEntropy ν (B.alg.comap S^[k]) Q.cells := by
  have hr : condKsEntropySeq (B.alg.comap S^[n+k]) S Q n ≤
      n * condEntropy ν (B.alg.comap S^[k]) Q.cells := by
    refine (letters (shifted_le B.le hS _) hS Q n).trans ?_
    have hsum := Finset.sum_le_sum (s := Finset.range n) fun j hj =>
      eachLetter B.le hb.inc hS Q k n j (Finset.mem_range.mp hj)
    simpa using hsum
  rw [condKsEntropySeq_def hS] at hr ⊢
  have hu := revealLong B.le hS (CountablyGenerated.comap B.l) hb.step.bound
    (ksJoin hS Q n) (n+k)
  rw [Nat.cast_add] at hu
  exact hu.trans (add_le_add le_rfl hr)

omit [StandardBorelSpace X] in
/-- Converting a finite block inequality to an entropy rate inequality,
with an overhead independent of the block length. -/
theorem limit (hT : MeasurePreserving T μ μ)
    (P : MeasurePartition μ ι) (R : MeasurePartition μ κ) {u c K : ℝ}
    (h : ∀ n : ℕ, n * u ≤ n * c + K +
      (ksEntropySeq T (joinPartition R P) n - ksEntropySeq T R n)) :
    u ≤ c + (ksEntropyPartition T (joinPartition R P) - ksEntropyPartition T R) := by
  have ht := ((tendsto_const_nhds (x := c)).add
    (tendsto_const_div_atTop_nhds_zero_nat K)).add
    ((tendsto_ksEntropySeq hT (joinPartition R P)).sub (tendsto_ksEntropySeq hT R))
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr := div_le_div_of_nonneg_right (h n) hpos.le
  rwa [add_div, add_div, sub_div, mul_div_cancel_left₀ _ hpos.ne',
    mul_div_cancel_left₀ _ hpos.ne'] at hr

/-- A finite observation of the next upper label, and an arbitrary finite
observation downstairs. This form still remembers their joint entropy. -/
theorem observation (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hπ : MeasurePreserving π μ ν) (h : Function.Semiconj π T S)
    (hA : A.alg ≤ A.alg.comap T) (hb : ObservationData ν S B b)
    (hp : ∀ᵐ x ∂μ, 0 < (A.law μ x).real {y | B.l (π y) = B.l (π x)})
    (P : MeasurePartition μ ι) (hP : generatedSigmaAlgebra μ P ≤ A.alg.comap T)
    (Q : MeasurePartition ν κ) :
    condEntropy μ A.alg P.cells ≤ b +
      (ksEntropyPartition T (joinPartition (Q.pulledBack hπ) P) - ksEntropyPartition S Q) := by
  let C := B.pull π hπ.measurable
  let e := A.exp μ C
  have hpos : ∀ᵐ x ∂μ, 0 < e.observed x := hp
  have hletter (n : ℕ) : (n : ℝ) * condEntropy μ A.alg P.cells ≤
      condKsEntropySeq A.alg T P n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add ih le_rfl).trans (nextA A.le hA hT P hP n)
  rw [← factor_relative_eq hS hπ h.comp_eq Q]
  have ht := (((tendsto_const_nhds (x := b)).add
    (generated B.le hb.inc hS hb.gen Q)).add
    ((e.bad_tendsto_zero hpos).mul_const (Real.log (Fintype.card ι)))).add_const
    (ksEntropyPartition T (joinPartition (Q.pulledBack hπ) P) -
      ksEntropyPartition T (Q.pulledBack hπ))
  rw [zero_mul, add_zero, add_zero] at ht
  refine ge_of_tendsto' ht fun k => limit hT P (Q.pulledBack hπ)
    (K := Real.log 2 + Real.log ((k : ℝ) + 1) + k * b) ?_
  intro n
  have hcode : Code A.alg C.alg e k := Code.ofKernel A.le C.l C.meas k
  have hs := (hcode.split A.le C.le hT P n).bound
  have hf := block hT hS hπ h B P Q n
  change condKsEntropySeq C.alg T P n ≤ _ at hf
  linarith only [hletter n, hs, hf, base_block hS hb Q k n]

end FactorComparison

/-- Partial entropy can increase under a lift by at most the relative KS
entropy. Only the upper KS entropy needs to be assumed finite. -/
theorem ObservationData.factor_le (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hπ : MeasurePreserving π μ ν) (h : Function.Semiconj π T S)
    (ha : ObservationData μ T A a) (hb : ObservationData ν S B b)
    (hfin : ksEntropy μ T ≠ ⊤)
    (hp : ∀ᵐ x ∂μ, 0 < (A.law μ x).real {y | B.l (π y) = B.l (π x)}) :
    a ≤ b + ((ksEntropy μ T).toReal - (ksEntropy ν S).toReal) := by
  have hle := ksEntropy_le_of_isFactorMap ⟨hπ, hS.measurable, h.comp_eq⟩ hT hS
  have hfin' := (hle.trans_lt (lt_top_iff_ne_top.mpr hfin)).ne
  apply ha.step.2
  rintro _ ⟨P, rfl⟩
  suffices hbound : (ksEntropy ν S).toReal ≤ b + (ksEntropy μ T).toReal -
      condEntropy μ A.alg P.P.cells by linarith only [hbound]
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_toReal hfin' (ne_bot_of_le_ne_bot EReal.zero_ne_bot (ksEntropy_nonneg hS))]
  refine iSup_le fun k => iSup_le fun Q => EReal.coe_le_coe ?_
  have hu : ksEntropyPartition T (joinPartition (Q.pulledBack hπ) P.P) ≤
      (ksEntropy μ T).toReal := by
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_toReal hfin (ne_bot_of_le_ne_bot EReal.zero_ne_bot (ksEntropy_nonneg hT))]
    exact ksEntropyPartition_coe_le_ksEntropy hT _
  linarith only [hu, FactorComparison.observation hT hS hπ h ha.inc hb hp P.P P.coarser Q]

end InvariantGraphs
