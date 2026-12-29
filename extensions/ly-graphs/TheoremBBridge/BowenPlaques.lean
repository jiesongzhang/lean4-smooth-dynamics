import TheoremBBridge.BowenUniform
import SmoothDynamics.PartialGrowth

/-!
# Using pre-existing plaque labels with the orbit criterion

Agreement of a label with the finite observer is derived locally. The
label may have been chosen before the observer. In particular ordinary
local subordination suffices when every sufficiently narrow backward
tube contracts. We also record the common-cut comparison for canonical
observers, which can be used to assemble actual factor flags.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Entropy
open SmoothDynamics.GrowthTransport SmoothDynamics.Subordinate
open SmoothDynamics.LocalDimension SmoothDynamics.ConditionalPlaques
open SmoothDynamics.FastLeaves LedrappierYoung
open scoped Topology NNReal

namespace InvariantGraphs.Bowen

open PartitionBridge TwoSided

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {S : Set X} {a b ε δ C t : ℝ} {p : Block X}

/-- Every positive rate is fast enough for a sufficiently narrow
exponential tube to have one and the same name. -/
theorem Regular.tube (hp : Regular μ p ε) (hi : MeasurePreserving T.symm μ μ) :
    ∀ᵐ x ∂μ, ∀ t : ℝ, 0 < t → ∃ r : ℝ, 0 < r ∧ ∀ y : X,
      (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ r * Real.exp (-t * n)) →
      past T p.read x = past T p.read y := by
  obtain ⟨w, hw, _, _, h0, hc⟩ := hp.clear
  filter_upwards [hc T.symm hi] with x hx
  obtain ⟨δ, hδ, hclear⟩ := hx
  intro t ht
  obtain ⟨K, hK⟩ := (((hasRate_exp (-t)).div h0).tendsto_zero (by linarith)).bddAbove_range
  let M := max K 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨δ / 2 / M, div_pos (half_pos hδ) hM, fun y hy => funext fun n => ?_⟩
  have he : Real.exp (-t * n) ≤ M * w n :=
    (div_le_iff₀ (hw n)).mp ((hK (mem_range_self n)).trans (le_max_left _ _))
  apply hclear
  refine (hy n).trans_lt ((mul_le_mul_of_nonneg_left he (div_pos (half_pos hδ) hM).le).trans_lt ?_)
  rw [← mul_assoc, div_mul_cancel₀ _ hM.ne']
  exact mul_lt_mul_of_pos_right (half_lt_self hδ) (hw n)

variable {A B : Label X}

/-- Geometric conditions on a pre-existing terminal label. In a
neighbourhood of the centre its atom contracts exponentially into the
past and contains all points staying sufficiently close for the whole
past. All constants other than the latter closeness threshold may vary
with the centre. -/
def Plaques (μ : Measure X) (T : X ≃ X) (S : Set X) (A : Label X) (ε : ℝ) : Prop :=
  ∀ᵐ x ∂μ, ∃ r C a : ℝ, 0 < r ∧ 0 < C ∧ 0 < a ∧ ∀ y ∈ S, dist x y < r →
    (A.l x = A.l y → ∀ n : ℕ,
      dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * Real.exp (-a * n)) ∧
    ((∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) < ε) → A.l x = A.l y)

theorem Plaques.of_subordinate (ha : 0 < a)
    (hc : ContractsPast T ε (Real.exp (-a)))
    (hs : LocallySubordinate μ T δ (Real.exp (-a)) A.l) : Plaques μ T S A ε := by
  filter_upwards [hs] with x hx
  obtain ⟨r, hr, hin, hout⟩ := hx
  refine ⟨r, r, a, hr, hr, ha, fun y _ hy => ⟨fun he n => ?_, fun hd => ?_⟩⟩
  · rw [mul_comm (-a), Real.exp_nat_mul]
    exact ((hout he.symm).1 n).trans (mul_le_mul_of_nonneg_right hy.le (by positivity))
  · exact (show A.l y = A.l x from hin ⟨hc x y hd, (dist_comm y x).trans_lt hy⟩).symm

/-- Use continuity for the finite prefix only. The whole remaining
tail fits one exponential tube by slack in its rate. -/
theorem Plaques.sameGerm (H : Plaques μ T S A ε) (hi : MeasurePreserving T.symm μ μ)
    (hci : Continuous T.symm) (hp : Regular μ p ε) :
    SameGerm μ S A (past T p.read) := by
  filter_upwards [H, hp.tube hi] with x hx ht
  obtain ⟨r, C, a, hr, hC, ha, h⟩ := hx
  obtain ⟨u, hu, he⟩ := ht _ (half_pos ha)
  have hz := (((hasRate_const hC).mul (hasRate_exp (-a))).div
    ((hasRate_const hu).mul (hasRate_exp (-(a/2))))).tendsto_zero (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hz.eventually_lt_const zero_lt_one)
  have hfin : ∀ᶠ y in 𝓝 x, ∀ n ∈ Finset.range N,
      dist (T.symm^[n] x) (T.symm^[n] y) < u * Real.exp (-(a/2) * n) := by
    refine (eventually_all_finset _).mpr fun n _ => ?_
    exact (continuousAt_const.dist (hci.iterate n).continuousAt).eventually_lt_const
      (by simpa using mul_pos hu (Real.exp_pos (-(a/2) * n)))
  obtain ⟨s, hs, hpre⟩ := Metric.mem_nhds_iff.mp hfin
  refine ⟨min r s, lt_min hr hs, fun y hy hxy => ?_⟩
  obtain ⟨h₁, h₂⟩ := h y hy (lt_min_iff.mp hxy).1
  refine ⟨fun hh => he y ?_, fun hh => h₂ fun n => hp.fine _ _ (congrFun hh n)⟩
  intro n
  rcases lt_or_ge n N with hn | hn
  · exact (hpre (show y ∈ ball x s from (dist_comm y x).trans_lt (lt_min_iff.mp hxy).2)
      n (Finset.mem_range.mpr hn)).le
  · exact (h₁ hh n).trans ((div_lt_one (mul_pos hu (Real.exp_pos _))).mp (hN n hn)).le

section Factor

variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y]
    {m : Measure Y} {g : Y ≃ Y} {q : Block Y}

/-- A backward contraction estimate upstairs suffices for the projection
condition. No geometric information on the lower labels besides regularity
of the observation is needed. -/
theorem Regular.atCut (hp : Regular μ p ε) (hq : Regular m q δ)
    (hi : Measurable T.symm) (hg : MeasurePreserving g.symm m m)
    (h : PastBound T ε C a) (ht : 0 < t) (hta : t < a) :
    FastProjection.AtCut μ m T g (pastLabel T hi p.meas)
      (pastLabel g hg.measurable q.meas) t := by
  refine ⟨univ, univ, ae_of_all _ mem_univ, ae_of_all _ mem_univ,
    ae_of_all _ fun x => ⟨1, zero_lt_one, fun y _ _ he => ?_⟩, ?_⟩
  · refine mem_iff_exp_bound.mpr ⟨a, hta, max C 0, le_max_right _ _, .of_forall fun n => ?_⟩
    rw [mul_comm (-a), Real.exp_nat_mul]
    exact (h _ _ (fun j => hp.fine _ _ (congrFun he j)) n).le.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · filter_upwards [hq.tube hg] with x hx
    obtain ⟨r, hr, hh⟩ := hx _ ht
    exact ⟨r, hr, fun y _ _ hy => hh y hy⟩

end Factor

variable [IsProbabilityMeasure μ] [CompactSpace X] [BorelSpace X]

/-- The criterion used in `theoremB_rectangles`, with the actual terminal
labels. There is no symbol, generating property or mass rate among the
hypotheses. -/
theorem Bounds.coding_of_plaques (H : Bounds μ T S a b ε)
    (ht : MeasurePreserving T μ μ) (hf : Continuous T) (hi : Continuous T.symm)
    (hA : Plaques μ T S A ε) (hB : Plaques μ T.symm S B ε) : Coding μ T A B := by
  obtain ⟨p, hp⟩ := exists_regular μ H.scale
  have hi' : MeasurePreserving T.symm μ μ :=
    MeasurePreserving.symm ⟨T, ht.measurable, hi.measurable⟩ ht
  have hc := lt_min H.pos H.inv_pos
  obtain ⟨k, hk⟩ := horizon hc (min_le_left _ _)
  obtain ⟨l, hl⟩ := horizon hc (min_le_right _ _)
  refine ⟨p, fun n => centeredWord ht.measurable p.meas (k n),
    fun n => centeredWord hi'.measurable p.meas (l n), S, _, hc, H.full,
    hA.sameGerm hi' hi hp, hB.sameGerm ht hf hp, ?_, ?_,
    (H.words ht hi' hp).mono fun _ h => h hk hl⟩
  · exact fun n _ _ h => funext fun i => h _ ((Nat.le_of_lt_succ i.isLt).trans (hk.le n))
  · exact fun n _ _ h => funext fun i => h _ ((Nat.le_of_lt_succ i.isLt).trans (hl.le n))

/-- The formula for the conditional law of any geometrically compatible
terminal plaque, including one selected independently of the observer. -/
theorem Bounds.plaque_dimension (H : Bounds μ T S a b ε) (ht : Ergodic T μ)
    (hi : Continuous T.symm) (hA : Plaques μ T S A ε) :
    ∀ᵐ x ∂μ, HasLocalDimension (A.law μ x) x ((ksEntropy μ T).toReal / a) := by
  obtain ⟨p, hp⟩ := exists_regular μ H.scale
  have hi' : MeasurePreserving T.symm μ μ :=
    MeasurePreserving.symm ⟨T, ht.measurable, hi.measurable⟩ ht.toMeasurePreserving
  refine transfer (L := pastLabel T hi.measurable p.meas) H.full ?_ (H.conditional ht hi.measurable hp)
  filter_upwards [hA.sameGerm hi' hi hp] with x hx
  obtain ⟨r, hr, h⟩ := hx
  exact ⟨r, hr, fun y hy hxy => (h y hy hxy).symm⟩

end InvariantGraphs.Bowen
