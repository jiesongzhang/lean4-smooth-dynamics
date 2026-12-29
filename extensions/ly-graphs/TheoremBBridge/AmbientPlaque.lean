import TheoremBBridge.AmbientTests
import TheoremBBridge.NeutralBlock
import LedrappierYoung.FastPartitionTest

/-!
# A multiplicative estimate on terminal plaques

Use the charts of the slowest positive band. A shared chart at the
forward iterate of a typical centre controls chords between any two
nearby members of its plaque. This costs two factors of chart distortion,
both evaluated at the same centre.
-/

open InvariantGraphs InvariantGraphs.TwoSided.Counting

namespace LedrappierYoung

open MeasureTheory Set SmoothDynamics.FastLeaves

def LeafLipschitz {X : Type} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (T : X ≃ X) (ζ τ a : ℝ) : Prop :=
  ∃ (C : X → ℝ), Measurable C ∧ ∀ᵐ z ∂μ, ∃ r > 0, ∀ x y, y ∈ leaf T τ x →
    (∀ n : ℕ, dist (T.symm^[n] z) (T.symm^[n] x) ≤ r * scale (-ζ) n) →
    (∀ n : ℕ, dist (T.symm^[n] z) (T.symm^[n] y) ≤ r * scale (-ζ) n) →
    ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C z * scale (-a) n * dist x y

end LedrappierYoung

open Metric SmoothDynamics.FastLeaves

open MeasureTheory Set Filter ErgodicTheory
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung.RegularSplitting

variable {X : Type} [MeasurableSpace X] [MetricSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {K c σ : ℝ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

variable (R : RegularSplitting μ T A U k lam E rank)

variable {D : X → Set X} {p : X → X → EuclideanSpace ℝ (Fin d)}
    {f : X → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B M α τ a a' t ζ u : ℝ}

include R in
theorem leaf_lipschitz [IsProbabilityMeasure μ] (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (i : Fin k) (hχ : 0 < lam i)
    (hfast : ∀ j < i, t < lam j) (hslow : ∀ j > i, lam j < τ)
    (hgap : lam i < t) (htau : τ < a) (ha : a < lam i) (hζ : 0 < ζ) :
    LeafLipschitz μ T.toEquiv ζ τ a := by
  obtain ⟨c, σ, l, b, ξ, ν, G, ⟨GS⟩, ⟨GW⟩, ⟨GV⟩, hf, hl, hsl, hν, hc, hder⟩ :=
    R.split_charts hk hK P F i hfast hslow
  obtain ⟨a', hb, hb'⟩ := exists_between hgap
  obtain ⟨η, g, k₀, δ, ε, hm⟩ := MovingChart.band_rate_margins hν htau ha hb hb' hl
  have hg : 0 ≤ g := by linarith only [hm.gain, hm.loss_pos, hχ, hgap]
  let w := min η (ζ / 3)
  have hw : 0 < w := lt_min hm.loss_pos (by positivity)
  obtain ⟨C, H⟩ := hc (w / 2) (half_pos hw)
  obtain ⟨Y, r, hY, h₁, h₂, h₃, hr, hp, hsmall, hcost, hj, hself, charts⟩ :=
    H.construct_domains (η := w) hder ht.toMeasurePreserving (ht.toMeasurePreserving.symm T)
      R.set R.full R.inv GS GW GV hf hsl hm.band_pos hm.error_pos (half_lt_self hw)
  obtain ⟨L, _, haL, hD, hdomain⟩ := charts Y id Eq h₁ measurable_id (fun _ h => h) hself
    (fun _ _ _ _ h => h)
  have hA := (haL g hg).increase (min_le_left _ _)
  obtain ⟨_, hpρ, huρ, hjρ⟩ := metricRadius_bounds P.size hu hr hp hsmall
    (fun x => (hj x).trans ((half_lt_self hw).le.trans (min_le_right η (ζ / 3))))
  let J (x : X) := 4 / r x ^ 2 * C x
  refine ⟨fun x => J x ^ 2, hA.distortion_meas.pow_const 2, ?_⟩
  filter_upwards [h₂] with z hz
  refine ⟨_, hpρ z, ?_⟩
  intro x y hleaf hx hy n
  have hprev : MapsTo T.symm Y Y := by
    intro w hw
    rw [← h₃, show T.toEquiv (T.symm w) = w from T.apply_symm_apply w]
    exact hw
  have hinside (v : X) (hv : ∀ i : ℕ,
      dist (T.symm^[i] z) (T.symm^[i] v) ≤ metricRadius u B r z * scale (-ζ) i) :
      L.Inside T.toEquiv z v := by
    intro i
    have hdist := (dist_comm _ _).le.trans ((hv i).trans (radius_past hpρ hjρ z i))
    obtain ⟨hu', hv'⟩ := P.follows_at hball hs hY hp hcost huρ (hprev.iterate i hz) hdist
    exact hdomain z hz i _ hu' hv'
  have hx' := hinside x hx
  have hy' := hinside y hy
  have hc := (hA.chord (.of_derivative hm hD) hz hx' hy' hleaf).1 n
  have hb : dist (L.read z 0 x) (L.read z 0 y) ≤ J z * dist x y := by
    simpa only [J, id_eq, Function.iterate_zero_apply, scale, Nat.cast_zero, zero_mul,
      Real.exp_zero, mul_one] using hA.read_bound z hz 0 _ (hx' 0) _ (hy' 0)
  have hJ : 0 ≤ J z := (zero_le_one.trans hA.size).trans (hA.distortion z)
  refine hc.trans ((mul_le_mul_of_nonneg_left hb
    (mul_nonneg hJ (scale_pos _ _).le)).trans_eq ?_)
  change J z * scale (-a) n * (J z * dist x y) = _
  ring

end LedrappierYoung.RegularSplitting


open scoped NNReal

namespace LedrappierYoung

open Recurrent

variable {X : Type} [MeasurableSpace X] [MetricSpace X] {μ : Measure X}
    {T : X ≃ X} {ζ τ a χ : ℝ} {A : Label X} {L : ℝ≥0}

/-- At a fixed forward time, the neighbourhood of the initial centre can
be shrunk so that all nearby points of the atom follow the same chart.
Only the endpoint deformation factor needs a measurable bound. -/
theorem LeafLipschitz.expands (H : LeafLipschitz μ T ζ τ a)
    (ht : MeasurePreserving T μ μ) (hl : LipschitzWith L T) (hi : Continuous T.symm)
    (hζ : ζ < χ) (hτ : τ < χ) (hA : FastPartition μ T χ A) :
    PlaqueExpansion μ T A a := by
  obtain ⟨C, hC, h⟩ := H
  obtain ⟨U, b, hu, _, hb, _, hcont⟩ := hA
  obtain ⟨N, hN, hNm, hN₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hu)
  obtain ⟨v,hv,hv'⟩ := exists_between (max_lt hb (max_lt hζ hτ))
  obtain ⟨hbv,hζv,hτv⟩ := (show b < v ∧ ζ < v ∧ τ < v by simpa only [max_lt_iff] using hv)
  refine ⟨Nᶜ, C, hNm.compl, measure_eq_zero_iff_ae_notMem.mp hN₀, hC, fun m => ?_⟩
  filter_upwards [(ht.iterate m).quasiMeasurePreserving.ae h, hcont v hbv hv']
    with x hx hcx
  obtain ⟨r, hr, hlocal⟩ := hx
  obtain ⟨B, δ, hB, hδ, hdec⟩ := hcx
  let K := max 1 ((L : ℝ)^m)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hnear := weighted_near_of_decay hi hζv hB (div_pos hr hK) x
  let V := ball x δ ∩ {y | (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤
    B * scale (-v) n) → ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ r/K * scale (-ζ) n}
  have hp (y : X) (hy : y ∈ Nᶜ ∩ V) (he : A.l y = A.l x) :
      T^[m] y ∈ leaf T τ (T^[m] x) ∧ ∀ n : ℕ,
        dist (T.symm^[n] (T^[m] x)) (T.symm^[n] (T^[m] y)) ≤ r * scale (-ζ) n := by
    have hyU : y ∈ U := of_not_not fun h => hy.1 (hN h)
    have hd := hdec y hyU ((dist_comm x y).trans_lt (mem_ball.mp hy.2.1)) he.symm
    constructor
    · have h₀ : y ∈ leaf T τ x := by
        refine mem_iff_exp_bound.mpr ⟨v, hτv, B, hB.le, .of_forall fun n => ?_⟩
        rw [mul_comm (-v)]
        exact hd n
      suffices hall : ∀ k : ℕ, T^[k] y ∈ leaf T τ (T^[k] x) from hall m
      intro k
      induction k with
      | zero => exact h₀
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mem_apply_iff]
        exact ih
    intro n
    have hc : Function.Commute T.symm T := fun z => by rw [T.symm_apply_apply, T.apply_symm_apply]
    rw [hc.iterate_iterate n m x, hc.iterate_iterate n m y]
    have h₀ := (hl.iterate m).dist_le_mul_of_le (hy.2.2 hd n)
    rw [NNReal.coe_pow] at h₀
    refine h₀.trans ((mul_le_mul_of_nonneg_right (le_max_right 1 ((L:ℝ)^m))
      (mul_nonneg (div_pos hr hK).le (scale_pos _ _).le)).trans_eq ?_)
    rw [← mul_assoc, mul_div_cancel₀ _ hK.ne']
  refine ⟨V, inter_mem (ball_mem_nhds x hδ) hnear, ?_⟩
  intro y hy z hz he he'
  obtain ⟨hy₁, hy₂⟩ := hp y hy he
  obtain ⟨hz₁, hz₂⟩ := hp z hz he'
  have hh := hlocal _ _ (mem_trans (mem_symm hz₁) hy₁) hz₂ hy₂ m
  have hinv := (show Function.LeftInverse T.symm T from T.symm_apply_apply).iterate m
  rwa [hinv z, hinv y] at hh

end LedrappierYoung
