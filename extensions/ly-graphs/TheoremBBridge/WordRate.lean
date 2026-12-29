import LedrappierYoung.Words
import Terminal
import Mathlib.Data.Fin.Rev
import ErgodicTheory.Krieger.SMB.BreimanTelescoping

/-!
# The two mass rates of a future word

A finite observable need not generate. Reading its first symbol at time one
gives the same exponential rate for the ambient mass of a word and its
conditional mass given the entire past through time zero. Including the central
symbol in the word preserves both rates and gives a finite observation of
the opposite past.
-/

open MeasureTheory Filter Set ErgodicTheory.Krieger ErgodicTheory.Entropy
open SmoothDynamics.Subordinate SmoothDynamics.GrowthTransport
open InvariantGraphs.PartitionBridge

namespace LedrappierYoung

variable {X I : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace I] [Fintype I] [StandardBorelSpace I]
    {T : X ≃ X} {p : X → I} {μ : Measure X} [IsProbabilityMeasure μ]

/-- Conditional and ordinary word masses share a rate on one conull set.
The entropy is the entropy of the observed process. -/
theorem word_rates (ht : Ergodic T μ) (hi : Measurable T.symm) (hp : Measurable p) :
    ∀ᵐ x ∂μ, HasRate (fun n => (word ht.measurable hp n).mass (past T p) μ x)
      (-pastEntropy μ ht.measurable hp) ∧
      HasRate (fun n => μ.real ((word ht.measurable hp n).cell x))
        (-pastEntropy μ ht.measurable hp) := by
  let P := symbol μ (hp.comp ht.measurable)
  have hcell (x : X) (n : ℕ) :
      (word ht.measurable hp n).cell x = atomOf ht.toMeasurePreserving P n x := by
    ext y
    rw [atomOf, ksJoin_cells, ksJoinCells_apply, mem_iInter]
    have he (j : Fin n) :
        p (T^[j.val+1] x) = itinerary ht.toMeasurePreserving P n x j := by
      rw [Function.iterate_succ_apply']
      exact itinerary_spec ht.toMeasurePreserving P n x j
    constructor
    · intro h j
      change p (T (T^[j.val] y)) = _
      rw [← Function.iterate_succ_apply' (⇑T) j.val y, ← he]
      exact congrFun h j
    · intro h
      funext j
      change p (T^[j.val+1] y) = p (T^[j.val+1] x)
      rw [he, Function.iterate_succ_apply']
      exact h j
  have hpos : ∀ᵐ x ∂μ, ∀ n, μ (atomOf ht.toMeasurePreserving P n x) ≠ 0 := by
    refine ae_all_iff.mpr fun n => ?_
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact measure_nullAtom_eq_zero ht.toMeasurePreserving P n
  filter_upwards [factor_rate ht hi hp (measurable_id : Measurable (id : I → I)), hpos,
    ae_tendsto_div_infoFun ht P] with x hc hx hm
  refine ⟨hc, ?_⟩
  simp_rw [hcell, InvariantGraphs.Terminal.pastEntropy_eq_partition ht.toMeasurePreserving hi hp]
  refine ⟨Eventually.of_forall fun n => ENNReal.toReal_pos (hx n) (measure_ne_top _ _), ?_⟩
  simpa only [infoFun, neg_div, neg_neg, mul_neg, div_eq_inv_mul, measureReal_def] using hm.neg

/-- Symbols at times zero through n, including the central symbol. -/
def centeredWord (ht : Measurable T) (hp : Measurable p) (n : ℕ) : Block X :=
  ⟨Fin (n+1) → I, inferInstance, inferInstance, inferInstance,
    fun x j => p (T^[j.val] x), measurable_pi_iff.mpr fun j => hp.comp (ht.iterate j.val)⟩

omit [StandardBorelSpace X] in
theorem centeredWord_le_future (ht : Measurable T) (hp : Measurable p) (n : ℕ) :
    (centeredWord ht hp n).space.comap (centeredWord ht hp n).read ≤
      pastAlg T.symm p := by
  have hm : Measurable[pastAlg T.symm p] (past T.symm p) :=
    measurable_iff_comap_le.mpr le_rfl
  let _ : MeasurableSpace X := pastAlg T.symm p
  exact (measurable_pi_iff.mpr fun j : Fin (n+1) =>
    (measurable_pi_apply j.val).comp hm).comap_le

/-- Including the present gives the same ordinary and conditional mass rates. -/
theorem centeredWord_rates (ht : Ergodic T μ) (hi : Measurable T.symm) (hp : Measurable p) :
    ∀ᵐ x ∂μ, HasRate (fun n => (centeredWord ht.measurable hp n).mass (past T p) μ x)
      (-pastEntropy μ ht.measurable hp) ∧
      HasRate (fun n => μ.real ((centeredWord ht.measurable hp n).cell x))
        (-pastEntropy μ ht.measurable hp) := by
  have hI : MeasurePreserving T.symm μ μ :=
    MeasurePreserving.symm ⟨T, ht.measurable, hi⟩ ht.toMeasurePreserving
  have hword := word_rates ht hi hp
  filter_upwards [hword, hI.quasiMeasurePreserving.tendsto_ae hword,
    SmoothDynamics.ConditionalPlaques.ae_same_label (μ := μ) (measurable_past hi hp)]
      with x hx hx' hs
  have hc (n : ℕ) : (centeredWord ht.measurable hp n).mass (past T p) μ x =
      (word ht.measurable hp n).mass (past T p) μ x := by
    unfold Block.mass
    apply measureReal_congr
    filter_upwards [hs] with y hy
    constructor
    · exact fun h => funext fun j => congrFun h j.succ
    · intro h
      funext j
      exact Fin.cases (congrFun hy 0) (fun i => congrFun h i) j
  have hm (n : ℕ) : μ.real ((centeredWord ht.measurable hp n).cell x) =
      μ.real ((word ht.measurable hp (n+1)).cell (T.symm x)) := by
    let W := word ht.measurable hp (n+1)
    have he (z : X) : W.read (T.symm z) = (centeredWord ht.measurable hp n).read z := by
      funext j
      change p (T^[j.val+1] (T.symm z)) = _
      rw [Function.iterate_succ_apply, Equiv.apply_symm_apply]
      rfl
    have hcell : (centeredWord ht.measurable hp n).cell x = T.symm ⁻¹' W.cell (T.symm x) := by
      ext y
      change _ ↔ W.read (T.symm y) = W.read (T.symm x)
      rw [he, he]
      rfl
    have hmeas : MeasurableSet (W.cell (T.symm x)) := W.meas (measurableSet_singleton _)
    rw [hcell, measureReal_def, hI.measure_preimage hmeas.nullMeasurableSet]
    rfl
  simp_rw [hc, hm]
  exact ⟨hx.1, hx'.2.succ⟩

end LedrappierYoung

namespace InvariantGraphs.TwoSided

-- Adapted from lean4-ledrappier-young, LedrappierYoung/InverseEntropy.lean.
-- The pinned release here predates that module.
/-- Entropy is invariant under time reversal, by reindexing finite blocks. -/
theorem ksEntropy_symm {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X ≃ᵐ X} (h : MeasurePreserving T μ μ) :
    ksEntropy μ T.symm = ksEntropy μ T := by
  unfold ksEntropy
  refine iSup_congr fun k => iSup_congr fun P => congrArg (fun x : ℝ => (x : EReal)) ?_
  apply tendsto_nhds_unique (tendsto_ksEntropySeq (h.symm T) P)
  apply (tendsto_ksEntropySeq h P).congr
  intro n
  suffices he : ksEntropySeq T.symm P n = ksEntropySeq T P n by rw [he]
  let r := Equiv.arrowCongr (Fin.revPerm (n := n)) (Equiv.refl (Fin k))
  rw [ksEntropySeq_def (h.symm T), ksEntropySeq_def h,
    ← entropy_pullback (h.iterate (n - 1)) (ksJoin (h.symm T) P n),
    ← entropy_reindex μ r (ksJoin h P n).cells]
  refine congrArg (entropy μ) (funext fun f => ?_)
  simp only [MeasurePartition.pullback_cells, ksJoin_cells, ksJoinCells_apply, preimage_iInter]
  refine iInter_congr_of_surjective Fin.rev Fin.rev_surjective fun i => ?_
  have hsub : n - 1 = i.val + i.rev.val := by rw [Fin.val_rev]; omega
  have hleft : Function.LeftInverse T.symm T := T.symm_apply_apply
  ext x
  symm
  change (⇑T.symm)^[i.val] ((⇑T)^[n - 1] x) ∈ P.cells (f i) ↔
    (⇑T)^[i.rev.val] x ∈ P.cells (f i.rev.rev)
  rw [hsub, Function.iterate_add_apply, hleft.iterate, Fin.rev_rev]

end InvariantGraphs.TwoSided
