import PesinBridge.TerminalComparison
import PesinBridge.SlowCone

/-!
# Packing by a weighted distance on finite backward orbits

At depth i the weight is exp(-c (n-i)). On a single transverse section
the slow cone absorbs the possible growth of the charts away from the
return time n. This reduces overlap to local chart inequalities, without
a bound on the number of charts or any global injectivity assumption.
-/

open Set Filter MeasureTheory
open RenormalisationCLT.Pesin.Maldonado

noncomputable section

namespace SmoothDynamics.Pesin

variable {X Y : Type} [MetricSpace Y]
    {n : ℕ} {P : ℕ → X → Y} {C : Set X} {c r B ε : ℝ}

/-- The oldest point has weight one. The first argument of P indexes
depth in the past. -/
def terminalDist (P : ℕ → X → Y) (c : ℝ) (n : ℕ) (x y : X) : ℝ :=
  (Finset.range (n+1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    fun i => Real.exp (-(c * ((n : ℝ) - i))) * dist (P i x) (P i y)

theorem terminalDist_le_iff {x y : X} :
    terminalDist P c n x y ≤ r ↔
      ∀ i ≤ n, dist (P i x) (P i y) ≤ Real.exp (c * ((n : ℝ) - i)) * r := by
  simp only [terminalDist, Finset.sup'_le_iff, Finset.mem_range, Nat.lt_succ_iff,
    Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]

theorem continuousOn_terminalDist [MetricSpace X] (hP : ∀ i ≤ n, ContinuousOn (P i) C) (c : ℝ) :
    ContinuousOn (Function.uncurry (terminalDist P c n)) (C ×ˢ C) := by
  refine ContinuousOn.finset_sup'_apply (f := fun (i : ℕ) (p : X × X) =>
    Real.exp (-(c * ((n : ℝ) - i))) * dist (P i p.1) (P i p.2))
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n)) ?_
  intro i hi
  have h := hP i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  exact continuousOn_const.mul (continuous_dist.comp_continuousOn
    ((h.comp continuousOn_fst mapsTo_fst_prod).prodMk (h.comp continuousOn_snd mapsTo_snd_prod)))

theorem terminalDist_self (x : X) : terminalDist P c n x x = 0 := by
  simp only [terminalDist, dist_self, mul_zero, Finset.sup'_const]

theorem terminalDist_comm (x y : X) : terminalDist P c n x y = terminalDist P c n y x := by
  exact Finset.sup'_congr _ rfl (fun i _ => by rw [dist_comm])

variable {du ds k : ℕ} {a b K δ β t D l : ℝ}

/-- Local comparison at two centers. The chart Lipschitz bound may
grow exponentially with distance from the final return time. -/
theorem GapSequence.terminalDist_le (S : GapSequence du ds a b K δ)
    {x y : X} {A : Coord du ds →L[ℝ] Coord du ds} {v p q : Coord du ds}
    (hl : Real.exp b + δ ≤ Real.exp l) (ha : Real.exp l ≤ Real.exp a - δ)
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ 1 / 4)
    (he : (A p + v).1 = (A q + v).1) (hB : 0 ≤ B) (hc : l + ε ≤ c)
    (hchart : ∀ i ≤ n, dist (P i x) (P i y) ≤
      B * Real.exp (ε * ((n : ℝ) - i)) * ‖S.past p i - S.past q i‖) :
    terminalDist P c n x y ≤ B * ‖S.past p n - S.past q n‖ := by
  apply terminalDist_le_iff.mpr
  intro i hi
  have hs := S.past_le_of_section hl ha hA he i hi
  refine (hchart i hi).trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
  have hx : 0 ≤ (n : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hi)
  have hw := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc hx)
  rw [add_mul, Real.exp_add] at hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (by positivity))
  exact le_of_eq (by ring)

/-- A local test for terminal packing. The map h reads a common terminal
coordinate for a point in a source region. Intersecting regions only
require a pairwise representation in a single adapted chart. -/
theorem terminalComparison_of_charts [MetricSpace X] {U : Set (Eu ds)} {ρ : X → Eu ds}
    (hP : ∀ i ≤ n, ContinuousOn (P i) C) (z : X → Eu k) (W : X → Set (Eu ds))
    (h : Eu ds → Eu k) (hr : 0 < r) (hB : 1 ≤ B)
    (hl : Real.exp b + δ ≤ Real.exp l) (ha : Real.exp l ≤ Real.exp a - δ)
    (hc : l + ε ≤ c)
    (hlocal : ∀ x ∈ C, SupportedPacket du ds a b K δ β t D n U
      (ρ '' (C ∩ {y | terminalDist P c n x y ≤ r})) (W x))
    (hsupport : ∀ x ∈ C, ∀ w ∈ W x, dist (z x) (h w) ≤ B * r)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, (W x ∩ W y).Nonempty →
      ∃ (S : GapSequence du ds a b K δ) (A : Coord du ds →L[ℝ] Coord du ds)
        (v p q : Coord du ds), ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ 1 / 4 ∧
        (A p + v).1 = (A q + v).1 ∧
        (∀ i ≤ n, dist (P i x) (P i y) ≤
          B * Real.exp (ε * ((n : ℝ) - i)) * ‖S.past p i - S.past q i‖) ∧
        ‖S.past p n - S.past q n‖ ≤ B * dist (z x) (z y)) :
    TerminalComparison du ds k a b K δ β t D (B * B + 2 * B) n U C ρ := by
  refine ⟨terminalDist P c n, r, W, z, hr, continuousOn_terminalDist hP c,
    fun x _ => terminalDist_self x, fun x _ y _ => terminalDist_comm x y, hlocal, ?_⟩
  intro x hx y hy hxy
  have hB' : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨S, A, v, p, q, hA, he, hchart, hend⟩ := hpair x hx y hy hxy
  constructor
  · have hd := S.terminalDist_le hl ha hA he hB' hc hchart
    refine hd.trans ((mul_le_mul_of_nonneg_left hend hB').trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) dist_nonneg
  · obtain ⟨w, hxw, hyw⟩ := hxy
    refine (dist_triangle_right _ _ (h w)).trans
      ((add_le_add (hsupport x hx w hxw) (hsupport y hy w hyw)).trans ?_)
    rw [← add_mul, ← two_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hr.le

end SmoothDynamics.Pesin
