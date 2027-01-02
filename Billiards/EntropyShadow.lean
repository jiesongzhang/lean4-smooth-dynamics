module

public import Billiards.EntropyRoof
public import Billiards.EntropyGrowth

/-!
# Shadowing in flow time

All orbits in the same base record lie close at collision times. To keep
their flight times synchronized, record the residue of a time bin only at
multiples of q. The tolerance of the base record may depend on q.
-/

@[expose] public section

namespace Billiards.Entropy.RoofData

open Timing

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  {F : X → X} {K : Set X} {G : Y → Y}
  (R : RoofData F K G) {x y : X} {s t ε η δ : ℝ}

/-- The two times can straddle a collision because the chart extends
continuously beyond the endpoint of each flight. -/
def ChartControl (ε η : ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ u ∈ Set.Icc 0 R.upper, ∀ v : ℝ,
    dist x y < η → |u-v| < η → dist (R.chart x u) (R.chart y v) < ε

theorem chart_control (compact : IsCompact K) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ R.ChartControl ε η := by
  obtain ⟨a, ha, h⟩ := Metric.uniformContinuousOn_iff.mp
    ((compact.prod isCompact_Icc).uniformContinuousOn_of_continuous R.chart_cont) ε he
  refine ⟨min a 1, lt_min ha one_pos, ?_⟩
  intro x hx y hy u hu v hxy huv
  obtain ⟨ha', h1⟩ := lt_min_iff.mp huv
  obtain ⟨hl, hr⟩ := abs_lt.mp h1
  have hv : v ∈ Set.Icc (-1) (R.upper + 1) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hu' : u ∈ Set.Icc (-1) (R.upper + 1) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine h (x,u) ⟨hx, hu'⟩ (y,v)
    ⟨hy, hv⟩ ?_
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨(lt_min_iff.mp hxy).1, by simpa [Real.dist_eq] using ha'⟩

def Resolution (η δ : ℝ) (q : ℕ) : Prop :=
  δ ≤ η ∧ ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → |R.roof x - R.roof y| ≤ η / 2 / q

theorem resolution (compact : IsCompact K) (he : 0 < η) {q : ℕ} (hq : 0 < q) :
    ∃ δ : ℝ, 0 < δ ∧ R.Resolution η δ q := by
  obtain ⟨a, ha, h⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous R.time_cont) (η / 2 / q) (by positivity)
  refine ⟨min a η, lt_min ha he, min_le_right _ _, ?_⟩
  intro x hx y hy hxy
  simpa [Real.dist_eq] using (h x hx y hy (lt_min_iff.mp hxy).1).le

theorem chart_compare (control : R.ChartControl ε η)
    (hx : x ∈ K) (hy : y ∈ K)
    (a : ℕ) (i : ℕ)
    (inflight : R.elapsed x i ≤ s + a ∧ s + a < R.elapsed x (i+1))
    (space : dist (F^[i] x) (F^[i] y) < η)
    (time : |R.arrival x s i - R.arrival y t i| < η) :
    dist (G^[a] (R.chart x s)) (G^[a] (R.chart y t)) < ε := by
  rw [R.step_iterate hx, R.step_iterate hy, R.chart_shift hx _ i, R.chart_shift hy _ i]
  have xi := R.invariant.iterate i hx
  have yi := R.invariant.iterate i hy
  refine control _ xi _ yi _ ?_ _ space ?_
  · obtain ⟨hl, hr⟩ := inflight
    rw [R.elapsed_succ] at hr
    exact ⟨by linarith, by linarith [R.hi _ xi]⟩
  · have diff : (s + a - R.elapsed x i) - (t + a - R.elapsed y i) =
        -(R.arrival x s i - R.arrival y t i) := by unfold arrival; ring
    rwa [diff, abs_neg]

theorem shadow {N q k n : ℕ} (heta : 0 < η) (hq : 0 < q)
    (control : R.ChartControl ε η) (res : R.Resolution η δ q)
    (period : max R.upper η ≤ N * (η / 2))
    (horizon : R.upper + n ≤ (↑(q * k : ℕ) : ℝ) * R.lower)
    (hx : x ∈ K) (hy : y ∈ K) (hs : s ∈ Set.Icc 0 (R.roof x)) (ht : t ∈ Set.Icc 0 (R.roof y))
    (base : ∀ i < q*k, dist (F^[i] x) (F^[i] y) < δ)
    (sampled : ∀ j < k, tick N (η / 2) (R.arrival x s (q*j)) =
      tick N (η / 2) (R.arrival y t (q*j))) :
    ∀ a < n, dist (G^[a] (R.chart x s)) (G^[a] (R.chart y t)) < ε := by
  have su := hs.2.trans (R.hi _ hx)
  have tu := ht.2.trans (R.hi _ hy)
  obtain ⟨per, pen⟩ := max_le_iff.mp period
  have start : |R.arrival x s 0 - R.arrival y t 0| ≤ N * (η / 2) := by
    simp only [arrival, elapsed_zero, add_zero]
    exact abs_le.mpr ⟨by linarith [hs.1, ht.1], by linarith [hs.1, ht.1]⟩
  have corr := track (by positivity : 0 < η / 2) hq (by linarith : 2 * (η / 2) ≤ N * (η / 2))
    (R.arrival_nonneg hx su) (R.arrival_nonneg hy tu) start
    (fun i hi => by
      rw [R.arrival_step, R.arrival_step]
      exact res.2 _ (R.invariant.iterate i hx) _ (R.invariant.iterate i hy) (base i hi))
    sampled
  intro a ha
  have ha' : (a : ℝ) < n := by exact_mod_cast ha
  have reach := horizon.trans (R.elapsed_lower hx _)
  obtain ⟨i, hi, h⟩ := R.in_flight x (s + a) (add_nonneg hs.1 (Nat.cast_nonneg _))
    ((add_lt_add_of_le_of_lt su ha').trans_le reach)
  exact R.chart_compare control hx hy a i h ((base i hi).trans_le res.1)
    (by linarith [corr i hi])

/-- With one extra timing color every q returns, a base record gives a
record for the suspension at the new time horizon. -/
theorem lift_records {b N q k n : ℕ} (heta : 0 < η) (hq : 0 < q)
    (control : R.ChartControl ε η) (res : R.Resolution η δ q)
    (period : max R.upper η ≤ N * (η / 2))
    (horizon : R.upper + n ≤ (↑(q * k : ℕ) : ℝ) * R.lower)
    (H : HasRecords F K δ (q*k) b) :
    HasRecords G R.region ε n (b * (N+1)^k) := by
  obtain ⟨tag, close⟩ := H
  have section_rep : ∀ z : R.region, ∃ x : K, ∃ t : ℝ, t ∈ Set.Icc 0 (R.roof x.val) ∧
      z.val = R.chart x.val t := by
    rintro ⟨z, x, hx, t, ht, e⟩
    exact ⟨⟨x, hx⟩, t, ht, e⟩
  choose c a hphase hrep using section_rep
  let recd : R.region → Fin b × (Fin k → Fin (N+1)) :=
    fun z => (tag (c z), fun j => tick N (η / 2) (R.arrival (c z).val (a z) (q*j.val)))
  apply hasRecords_of_fintype recd
  · simp
  · intro z w h
    rw [hrep z, hrep w]
    have first : tag (c z) = tag (c w) := congrArg Prod.fst h
    have second := congrArg Prod.snd h
    exact R.shadow heta hq control res period horizon (c z).property (c w).property
      (hphase z) (hphase w) (close _ _ first) (fun j hj => congrFun second ⟨j, hj⟩)

end Billiards.Entropy.RoofData
