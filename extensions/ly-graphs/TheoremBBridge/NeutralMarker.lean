import TheoremBBridge.NeutralBlock
import LedrappierYoung.TubeObservation
import LedrappierYoung.WindowBound
import LedrappierYoung.RecurrentCode

/-!
# From marker tubes to a uniform decay estimate on a fast leaf

The mesh budget comes from `MarkerDecay`. A zero exponent rules out its
midpoint argument on unrestricted chords. We first know a weak estimate
at late times from the definition of the fast leaf. At a visit to the
marker, a weak estimate for the whole remaining tail implies the strong
one by the local chord bound. Inducting downwards from the late visits
makes this uniform, with no bound on the gaps.
-/

open Filter MeasureTheory Metric Set SmoothDynamics.Subordinate SmoothDynamics.FastLeaves
open scoped NNReal

namespace LedrappierYoung.Recurrent

/-- The gap length `g` only has to pay for a window of radius
`N + 1 + g`. The initial fixed length is absorbed into the mesh. -/
private theorem marker_budget {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (N : ℕ) (L : ℝ≥0) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ε ≤ r/2 ∧
      ∀ g i : ℕ, i + 1 ≤ 2 * (N + 1 + g) →
        (L : ℝ)^i * (ε * scale (-D) g) ≤ (r/2) * scale (-t) (i+1) := by
  let D := 2 * ((L : ℝ) + t)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨r/2 * scale (-D) (N+1), D, mul_pos (half_pos hr) (scale_pos _ _), hD, ?_, ?_⟩
  · exact mul_le_of_le_one_right (half_pos hr).le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (neg_nonpos.mpr hD.le)))
  intro g i hi
  have hp : (L : ℝ)^i ≤ Real.exp (i * (L : ℝ)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ L.coe_nonneg
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
  refine (mul_le_mul_of_nonneg_right hp
    (mul_nonneg (mul_pos (half_pos hr) (scale_pos _ _)).le (scale_pos _ _).le)).trans ?_
  rw [mul_assoc (r/2), mul_left_comm _ (r/2)]
  apply mul_le_mul_of_nonneg_left _ (half_pos hr).le
  rw [scale, scale, scale, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hi' : (i : ℝ) + 1 ≤ 2 * ((N : ℝ) + 1 + g) := by exact_mod_cast hi
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
  unfold D
  linarith only [mul_le_mul_of_nonneg_right hi'
    (add_nonneg L.coe_nonneg ht.le), L.coe_nonneg]

variable {X : Type} [MetricSpace X] {T : X ≃ X} {K G : Set X}
    {L : ℝ≥0} {r t a ε D : ℝ} {N : ℕ}


variable {τ C : ℝ}

private theorem late_scale {a b C d : ℝ} (hab : a < b) (hC : 0 ≤ C) (hd : 0 < d) :
    ∀ᶠ n in atTop, C * scale a n ≤ d * scale b n := by
  filter_upwards [eventually_mul_scale_lt (div_pos (show 0 < C+1 by positivity) hd) hab]
    with n hn
  rw [div_mul_eq_mul_div, div_lt_iff₀ hd, mul_comm _ d] at hn
  exact (mul_le_mul_of_nonneg_right (lt_add_one C).le (scale_pos _ _).le).trans hn.le

private theorem marker_leaf (hr : 0 < r) (ht : 0 < t) (hta : 2*t < a) (htτ : t < τ)
    (hC : 0 < C) (hlip : LipschitzWith L T.symm)
    (H : LeafTube T K r t τ a C)
    (htube : ∀ x ∈ G, ∃ z ∈ K, ∀ n : ℕ,
      dist (T.symm^[n] z) (T.symm^[n] x) ≤ (r/2) * scale (-t) n)
    (hε : ε ≤ r/2)
    (hbudget : ∀ g i : ℕ, i + 1 ≤ 2 * (N + 1 + g) →
      (L : ℝ)^i * (ε * scale (-D) g) ≤ (r/2) * scale (-t) (i+1))
    (hN : ∀ i ≥ N, C * scale (-(a/2)) i ≤ (r/2) * scale (-t) i)
    {x y : X} (hx : x ∈ G) (hxy : y ∈ leaf T τ x)
    (hd : ∀ m n : ℕ, (∀ i : ℕ, i < n → T.symm^[i] (T.symm^[m] x) ∉ G) →
      dist (T.symm^[m] x) (T.symm^[m] y) ≤ ε * scale (-D) n) :
    ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-a) n := by
  classical
  let d (m i : ℕ) := dist (T.symm^[i] (T.symm^[m] x)) (T.symm^[i] (T.symm^[m] y))
  let good (m : ℕ) := T.symm^[m] x ∈ G → ∀ i, d m i ≤ C * scale (-a) i
  have step (m : ℕ) (h : ∀ i, d m i ≤ r/2 * scale (-t) i) : good m := by
    intro hG
    obtain ⟨z, hz, hz'⟩ := htube _ hG
    exact H z hz _ _ (leaf_shift hxy m)
      (fun i => (hz' i).trans (mul_le_mul_of_nonneg_right
        (half_le_self hr.le) (scale_pos _ _).le))
      (fun i => (dist_triangle _ _ _).trans ((add_le_add (hz' i) (h i)).trans_eq (by ring)))
  have late : ∀ᶠ m in atTop, good m := by
    obtain ⟨b, hτ, A, hA, he⟩ := mem_iff_exp_bound.mp hxy
    obtain ⟨M, hM⟩ := eventually_atTop.1
      (he.and (late_scale (neg_lt_neg (htτ.trans hτ)) hA (half_pos hr)))
    filter_upwards [eventually_ge_atTop M] with m hm
    apply step
    intro i
    obtain ⟨h₁,h₂⟩ := hM (i + m) (by omega)
    rw [mul_comm (-b)] at h₁
    unfold d
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    refine (h₁.trans h₂).trans (mul_le_mul_of_nonneg_left ?_ (half_pos hr).le)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right
      (Nat.cast_le.mpr (Nat.le_add_right i m)) (neg_nonpos.mpr ht.le))
  obtain ⟨M, hM⟩ := eventually_atTop.1 late
  suffices all : ∀ m ≥ 0, good m from all 0 le_rfl hx
  induction M with
  | zero => exact hM
  | succ m ih =>
    apply ih
    intro k hk
    rcases hk.eq_or_lt with heq | hlt
    case inr => exact hM _ hlt
    subst k
    apply step
    intro i
    let hit (g : ℕ) := T.symm^[g] (T.symm^[m+1] x) ∈ G
    have short (g : ℕ) (hgap : ∀ j < g, ¬hit j) (hi : i ≤ 2 * (N + 1 + g)) :
        d m i ≤ r/2 * scale (-t) i := by
      unfold d
      cases i with
      | zero =>
        have h := hd m 0 (by simp)
        simpa only [Function.iterate_zero_apply, scale, Nat.cast_zero, zero_mul, Real.exp_zero,
          mul_one] using h.trans (mul_le_mul_of_nonneg_right hε (scale_pos _ _).le)
      | succ j =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          ← Function.iterate_succ_apply' T.symm m x, ← Function.iterate_succ_apply' T.symm m y]
        refine ((hlip.iterate j).dist_le_mul _ _).trans ?_
        rw [NNReal.coe_pow]
        exact (mul_le_mul_of_nonneg_left (hd (m+1) g hgap) (by positivity)).trans
          (hbudget g j hi)
    by_cases h : ∃ g, hit g
    · let g := Nat.find h
      by_cases hi : i ≤ 2 * (N + 1 + g)
      · exact short g (fun j hj => Nat.find_min h hj) hi
      have hg : T.symm^[g + (m+1)] x ∈ G := by
        rw [Function.iterate_add_apply]
        exact Nat.find_spec h
      have hl := hM (g + (m+1)) (by omega) hg (i - (g+1))
      have he : i - (g+1) + (g + (m+1)) = i + m := by omega
      unfold d at hl ⊢
      simp only [← Function.iterate_add_apply, he] at hl ⊢
      refine hl.trans (le_trans (mul_le_mul_of_nonneg_left ?_ hC.le) (hN i (by omega)))
      have hh : (i : ℝ) ≤ 2 * ((i - (g+1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : i ≤ 2 * (i - (g+1)))
      exact Real.exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ a by linarith only [ht, hta])])
    · exact short i (fun j _ hj => h ⟨j,hj⟩) (by omega)



variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- A preliminary measurable code for the intersection of the observed
past and the terminal fast leaf. The code is only needed to select a
common reference point before building the actual flag. -/
def LeafDecay {I : Type} (μ : Measure X) (T : X ≃ X) (w : X → I) (τ a : ℝ) : Prop :=
  ∃ (U : Set X) (c : X → ℕ → ℕ → Bool) (B : X → ℝ), MeasurableSet U ∧
    (∀ᵐ x ∂μ, x ∈ U) ∧ Measurable c ∧ Measurable B ∧ (∀ x, 1 ≤ B x) ∧
    ∀ x ∈ U, ∀ y ∈ U, (c x = c y ↔ past T w x = past T w y ∧ y ∈ leaf T τ x) ∧
      (c x = c y → ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ B x * scale (-a) n)

private theorem code_decay {I : Type} [MeasurableSpace I] [StandardBorelSpace I]
    {w : X → I} (hi : Ergodic T.symm μ) (hb : Continuous T.symm) (hw : Measurable w)
    (hm : MeasurableSet G) (hg : 0 < μ G) (ha : 0 < a) (ht : τ < a) (hC : 0 < C)
    (h : ∀ x ∈ G, ∀ y, past T w x = past T w y → y ∈ leaf T τ x →
      ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-a) n) :
    LeafDecay μ T w τ a := by
  let R (x y : X) := past T w x = past T w y ∧ y ∈ leaf T τ x
  have hback (x y : X) (he : R x y) : R (T.symm x) (T.symm y) :=
    ⟨funext (fun n => congrFun he.1 (n+1)), mem_symm_apply_iff.mpr he.2⟩
  obtain ⟨B, hB, hb'⟩ := return_envelope hi hback hm hg ha hC
    (fun x hx y hxy => h x hx y hxy.1 hxy.2)
  have hgood : ∀ᵐ x ∂μ, LeafEstimate T (past T w) univ τ a B x :=
    hb'.mono fun _ hx y _ he hl => hx y ⟨he, hl⟩
  obtain ⟨N, hN, hNm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  let := upgradeStandardBorel (ℕ → I)
  let := TopologicalSpace.metrizableSpaceMetric (ℕ → I)
  have hf := measurable_past hb.measurable hw
  obtain ⟨D, hD, hd⟩ := compact_cover hf MeasurableSet.univ (ae_of_all μ fun x => mem_univ x)
  obtain ⟨c, hcm, he⟩ := leaf_sections hb hf hB ht hD
  let U := Nᶜ ∩ ⋃ i, D i
  have hu (x : X) (hx : x ∈ U) : LeafEstimate T (past T w) univ τ a B x :=
    of_not_not fun h => hx.1 (hN h)
  refine ⟨U, c, fun x => max 1 (B x), hNm.compl.inter
    (MeasurableSet.iUnion fun i => (hD i).1.measurableSet), ?_, hcm, measurable_const.max hB,
    fun _ => le_max_left _ _, ?_⟩
  · filter_upwards [hd, measure_eq_zero_iff_ae_notMem.mp hn] with x hx hx'
    exact ⟨hx', mem_iUnion.mpr hx⟩
  intro x hx y hy
  have hc := he _ _ (hu x hx) (hu y hy) (mem_iUnion.mp hy.2)
  refine ⟨hc, fun hxy n => ?_⟩
  obtain ⟨heq, hl⟩ := hc.mp hxy
  exact (hu x hx y (mem_univ _) heq hl n).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (scale_pos _ _).le)

variable {m : ℕ} {π : X → Fin m → ℝ} {L' P J : ℝ≥0} {b : ℝ}

theorem leaf_observation (H : LeafTube T K r t τ a C)
    (hi : Ergodic T.symm μ) (hT : LipschitzWith L T) (hi' : LipschitzWith L' T.symm)
    (hπ : LipschitzWith P π) (hj : AntilipschitzWith J π)
    (hK : IsCompact K) (hμ : 0 < μ K) (hr : 0 < r) (hC : 0 < C)
    (ht : 0 < t) (htτ : t < τ) (ha : τ < a) (hta : 2*t < a) (hb : t < b) :
    ∃ w : X → ℕ × (Fin m → ℤ), Measurable w ∧ BoundedBranches T w ∧
      ClearPast μ T w univ b ∧ LeafDecay μ T w τ a := by
  obtain ⟨G, hm, hg, htube, hclear⟩ :=
    marker_tube hi.toMeasurePreserving hi'.continuous hK hμ (half_pos hr) ht hb
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (late_scale (show -(a/2) < -t by linarith only [hta]) hC.le (half_pos hr))
  obtain ⟨ε, D, he, hD, hε, hbudget⟩ := marker_budget hr ht N L'
  obtain ⟨w, hw, hbr, hc, hmesh⟩ :=
    marker_grid hi hT hπ hj hm hg (ht.trans hb) hclear he hD
  have hall := ae_all_iff.mpr fun m : ℕ =>
    (hi.toMeasurePreserving.iterate m).quasiMeasurePreserving.ae hmesh
  obtain ⟨U, hU, hUm, hU₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  have hg' : 0 < μ (G ∩ Uᶜ) := by
    rwa [measure_inter_conull (by rwa [compl_compl])]
  refine ⟨w, hw, hbr, hc, code_decay hi hi'.continuous hw (hm.inter hUm.compl) hg'
    ((ht.trans htτ).trans ha) ha hC ?_⟩
  intro x hx y hp hxy
  have hh := not_not.mp (mt (@hU x) hx.2)
  exact marker_leaf hr ht hta htτ hC hi' H htube hε hbudget hN hx.1 hxy
    (fun m n hn => hh m n hn _ (congrFun hp m))

end LedrappierYoung.Recurrent
