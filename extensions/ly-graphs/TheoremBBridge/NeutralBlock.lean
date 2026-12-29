import LedrappierYoung.SpectralDisks
import LedrappierYoung.CompactBlock

/-!
# Uniform backward decay inside fast leaves

The block is selected as in `SpectralWindows`, and the chord is read as in
`TerminalDecay`. Here the base point may differ from both endpoints.
Requiring the two endpoints to lie on the same fast leaf lets us take a
positive cutoff even in the presence of a zero exponent.
-/

namespace LedrappierYoung

open SmoothDynamics.FastLeaves

def LeafTube {X : Type} (T : X ≃ X) [MetricSpace X] (K : Set X) (r ζ τ a C : ℝ) : Prop :=
  ∀ z ∈ K, ∀ x y, y ∈ leaf T τ x →
    (∀ n : ℕ, dist (T.symm^[n] z) (T.symm^[n] x) ≤ r * scale (-ζ) n) →
    (∀ n : ℕ, dist (T.symm^[n] z) (T.symm^[n] y) ≤ r * scale (-ζ) n) →
    ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ C * scale (-a) n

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
theorem leaf_tube [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (i : Fin k) (hχ : 0 < lam i)
    (hfast : ∀ j < i, t < lam j) (hslow : ∀ j > i, lam j < τ)
     (hgap : lam i < t) (htau : τ < a) (ha : a < lam i) (hζ : 0 < ζ) :
    ∃ (Z : Set X) (v C : ℝ), IsCompact Z ∧ 0 < μ Z ∧ 0 < v ∧ 0 < C ∧
      LeafTube T.toEquiv Z v ζ τ a C := by
  obtain ⟨c, σ, l, b, ξ, ν, G, ⟨GS⟩, ⟨GW⟩, ⟨GV⟩, hf, hl, hsl, hν, hc, hder⟩ :=
    R.split_charts hk hK P F i hfast hslow
  obtain ⟨a', hb, hb'⟩ := exists_between hgap
  obtain ⟨η, g, k₀, δ, ε, hm⟩ := MovingChart.band_rate_margins hν htau ha hb hb' hl
  have hg : 0 ≤ g := by linarith only [hm.gain, hm.loss_pos, hχ, hgap]
  let w := min η (ζ / 3)
  have hw : 0 < w := lt_min hm.loss_pos (by positivity)
  obtain ⟨C, H⟩ := hc (w / 2) (half_pos hw)
  obtain ⟨Y, r, hY, h₁, h₂, h₃, hr, hp, hsmall, hcost, hj, hself, charts⟩ :=
    H.construct_variable (η := w) hder ht.toMeasurePreserving (ht.toMeasurePreserving.symm T)
      R.set R.full R.inv GS GW GV hf hsl hm.band_pos hm.error_pos (half_lt_self hw)
  obtain ⟨_, _, haL, _⟩ := charts Y id Eq h₁ measurable_id (fun _ h => h) hself
    (fun _ _ _ _ h => h)
  obtain ⟨hmρ, hpρ, huρ, hjρ⟩ := metricRadius_bounds P.size hu hr hp hsmall
    (fun x => (hj x).trans ((half_lt_self hw).le.trans (min_le_right η (ζ / 3))))
  obtain ⟨Z, v, J, hZ, hmZ, hz, hv, hJ, hvρ, hJC⟩ :=
    compact_block h₁ h₂ hmρ hpρ (haL g hg).distortion_meas
  refine ⟨Z, v, 2 * J, hZ, hmZ, hv, by positivity, ?_⟩
  intro z hzz x y hleaf hx hy n
  have hxy : MeasurableSet ({x, y} : Set X) := (measurableSet_singleton y).insert x
  have htrack (u : X) (hu' : u ∈ ({x, y} : Set X)) :
      Follows T.toEquiv D (fun a b => G a (p a b)) r z u := by
    apply P.follows_of_tracks hball hs hY h₃ hp hcost huρ (hz hzz)
    intro j
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hvρ z hzz)
      (scale_pos _ _).le).trans (radius_past hpρ hjρ z j))
    rcases mem_insert_iff.mp hu' with rfl | hu'
    · exact hx j
    · rw [mem_singleton_iff.mp hu']
      exact hy j
  obtain ⟨L, _, hL, hD⟩ := charts {x, y} (fun _ => z) (fun _ _ => True) hxy
    measurable_const (fun _ _ => hz hzz) htrack (fun _ _ _ _ _ => rfl)
  have hA := (hL g hg).increase (min_le_left _ _)
  have hx' : x ∈ ({x, y} : Set X) := mem_insert _ _
  have hy' : y ∈ ({x, y} : Set X) := mem_insert_of_mem _ (mem_singleton _)
  have hd := (hA.chord (.of_derivative hm hD) hx' (hA.native x hx')
    (hA.include_stay hx' hy' trivial (hA.self hy')) hleaf).1 n
  have hdist : dist (L.read x 0 x) (L.read x 0 y) ≤ 2 := by
    have hstart : ‖L.read x 0 y‖ ≤ 1 := by
      rw [hA.shared x hx' y hy' trivial]
      exact hA.start y hy'
    exact (dist_le_norm_add_norm _ _).trans ((add_le_add (hA.start x hx') hstart).trans
      (by norm_num : (1 : ℝ) + 1 ≤ 2))
  exact hd.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_right (hJC _ hzz) (scale_pos _ _).le) hdist
    dist_nonneg (mul_nonneg hJ.le (scale_pos _ _).le)).trans_eq (by ring))

end LedrappierYoung.RegularSplitting
