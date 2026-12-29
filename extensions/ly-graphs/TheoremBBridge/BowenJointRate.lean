import TheoremBBridge.BowenWeighted

/-!
# Joint masses in both directions at multiple rates

The two sides may use unrelated orderings of the same finite family.
The final mass is unconditional, including when only a strict subset of
the coordinates is retained. No independence is imposed on the symbols
within a time slice or between times.
-/

open MeasureTheory Filter Set
open SmoothDynamics.GrowthTransport SmoothDynamics.Subordinate
open SmoothDynamics.ConditionalPlaques LedrappierYoung

namespace InvariantGraphs.Bowen.Family

open scoped Classical

noncomputable section

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {T : X ≃ X}
    {p : ι → Block X} {ht : Measurable T} {a b : ι → ℝ}
    {c : ℝ} {s : Finset ι} {n : ℕ} {x y : X}

/-- A mixed word including the present in all retained coordinates. -/
def centered (p : ι → Block X) (ht : Measurable T) (a : ι → ℝ)
    (c : ℝ) (s : Finset ι) (n : ℕ) : Block X :=
  (part p s).pair (mixed p ht a c s n)

theorem centered_iff : y ∈ (centered p ht a c s n).cell x ↔
    ∀ i ∈ s, ∀ j ≤ stop c (a i) n, (p i).read (T^[j] y) = (p i).read (T^[j] x) := by
  rw [centered, Block.pair_cell, mem_inter_iff, mixed_iff]
  constructor
  · rintro ⟨h₀, h⟩ i hi (_ | j) hj
    · exact congrFun h₀ ⟨i, hi⟩
    · exact h i hi j hj
  · intro h
    exact ⟨funext fun i => h i i.prop 0 (Nat.zero_le _),
      fun i hi j hj => h i hi (j+1) hj⟩

theorem centered_coarser (hc : 0 < c) (ha : ∀ i, c ≤ a i) :
    (centered p ht a c s n).Coarser (centeredWord ht (joint p).meas n) := by
  intro y x h
  refine centered_iff.mpr fun i _ j hj => ?_
  exact congrFun (congrFun h ⟨j, Nat.lt_succ_of_le
    (hj.trans ((horizon_stop hc (ha i)).le n))⟩) i

variable [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem centered_rate (p : ι → Block X) (ht : Ergodic T μ) (hi : Measurable T.symm)
    (hc : 0 < c) (ha : ∀ i, c ≤ a i) (s : Finset ι) :
    ∀ᵐ x ∂μ, HasRate (fun n => (centered p ht.measurable a c s n).mass
      (past T (joint p).read) μ x) (-(c * weighted a (entropy μ p ht.measurable) s)) := by
  filter_upwards [mixed_rate p ht hi hc ha s,
    ae_same_label (μ := μ) (measurable_past hi (joint p).meas)] with x hx he
  have heq (n : ℕ) : (centered p ht.measurable a c s n).mass (past T (joint p).read) μ x =
      (mixed p ht.measurable a c s n).mass (past T (joint p).read) μ x := by
    unfold Block.mass centered
    rw [Block.pair_cell]
    apply measureReal_congr
    filter_upwards [he] with y hy
    exact and_iff_right (show y ∈ (part p s).cell x from congrArg (keep p s) (congrFun hy 0))
  simpa only [heq] using hx

/-- The two stopped-word probabilities have additive rates. This also
handles ties in either speed list and the empty coordinate set. -/
theorem joint_rate (p : ι → Block X) (ht : Ergodic T μ) (hi : Measurable T.symm)
    (hc : 0 < c) (ha : ∀ i, c ≤ a i) (hb : ∀ i, c ≤ b i) (s : Finset ι) :
    ∀ᵐ x ∂μ, HasRate (fun n => μ.real ((centered p ht.measurable a c s n).cell x ∩
      (centered p hi b c s n).cell x))
      ((weighted a (entropy μ p ht.measurable) s + weighted b (entropy μ p hi) s) * -c) := by
  have hr : Ergodic T.symm μ := Ergodic.symm (e := ⟨T, ht.measurable, hi⟩) ht
  have hP := centeredWord_rates ht hi (joint p).meas
  have hQ := centeredWord_rates hr ht.measurable (joint p).meas
  have hU (n : ℕ) : (centered p ht.measurable a c s n).Coarser
      (centeredWord ht.measurable (joint p).meas n) := centered_coarser hc ha
  have hV (n : ℕ) : (centered p hi b c s n).Coarser
      (centeredWord hi (joint p).meas n) := centered_coarser hc hb
  have h := TwoSided.pair_rate (measurable_past hi (joint p).meas)
    (measurable_past (T := T.symm) ht.measurable (joint p).meas) hU hV
    (fun n => (hU n).alg.trans (centeredWord_le_future ht.measurable (joint p).meas n))
    (hP.mono fun _ h => h.2) (hP.mono fun _ h => h.1)
    (hQ.mono fun _ h => h.2) (hQ.mono fun _ h => h.1)
    (centered_rate p ht hi hc ha s) (centered_rate p hr ht.measurable hc hb s)
  simpa only [Block.pair_cell, show ∀ u v : ℝ, (u + v) * -c = -(c*u) + -(c*v)
    by intros; ring] using h

/-- Monotonicity of the partial process entropies, including the
case in which different coordinates carry redundant information. -/
theorem entropy_mono (p : ι → Block X) (ht : Ergodic T μ) (hi : Measurable T.symm) :
    Monotone (entropy μ p ht.measurable) := by
  intro s d hsd
  obtain ⟨x, hs, hd⟩ := ((factor_rate ht hi (joint p).meas (keep_meas p s)).and
    (factor_rate ht hi (joint p).meas (keep_meas p d))).exists
  apply neg_le_neg_iff.mp
  apply hd.le_of_bounded hs zero_lt_one
  refine .of_forall fun n => ?_
  rw [one_mul]
  exact measureReal_mono fun _ h => word_coarser ht.measurable (part p s).meas
    (part p d).meas (fun _ _ he => funext fun i => congrFun he ⟨i, hsd i.prop⟩) (le_refl n) h

end
end InvariantGraphs.Bowen.Family
