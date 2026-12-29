import TheoremBBridge.AmbientCone

/-!
# A local two-sided estimate on a regular block

Use one chart at a fixed forward visit and read its middle component
at time zero. There are finitely many chart domains to intersect after
the visit time has been chosen. The neighbourhood is allowed to depend
on the visit time.
-/

open MeasureTheory Metric Filter Set
open scoped Topology NNReal

namespace LedrappierYoung

/-- The tail term has a uniform negative exponent. The size of the
centre coordinate term may depend on the fixed chart segment. -/
def CenterPatch {X : Type} [MeasurableSpace X] [MetricSpace X]
    (μ : Measure X) (T : X ≃ X) (m : ℕ) : Prop :=
  ∃ (Y : Set X) (C : X → ℝ) (a : ℝ), MeasurableSet Y ∧ (∀ᵐ x ∂μ, x ∈ Y) ∧
    Measurable C ∧ 0 < a ∧ ∀ l : ℕ, ∀ z : X, T^[l] z ∈ Y →
    ∃ (O : Set X) (f : X → EuclideanSpace ℝ (Fin m)) (L : ℝ),
      IsOpen O ∧ z ∈ O ∧ ContinuousOn f O ∧ (∀ x ∈ O, ‖f x‖ ≤ 4) ∧ 0 < L ∧
      ∀ x ∈ O, ∀ y ∈ O,
        dist x y ≤ L * dist (f x) (f y) + C (T^[l] z) * scale (-a) l *
          max (dist (T^[l] x) (T^[l] y)) (dist (T.symm^[l] x) (T.symm^[l] y))

namespace MovingChart

variable {X S U : Type} [MetricSpace X]
    [NormedAddCommGroup S] [NormedAddCommGroup U]
    [NormedSpace ℝ U]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace U]
    {m : ℕ} {G : MovingChart X S (EuclideanSpace ℝ (Fin m)) U} {T : X ≃ X} {Y : Set X} {pairs : X → X → Prop}
    {τ a b g θ B η r κ R : ℝ} {C : X → ℝ}


theorem Atlas.center_patch {μ : Measure X} (H : G.Atlas T Y pairs g θ B C)
    (P : G.Estimates Y τ a b g η r κ R) (hfull : ∀ᵐ x ∂μ, x ∈ Y)
    (hT : Continuous T) (hi : Continuous T.symm)
    (hK : ∀ x n, G.K x n = closedBall 0 4)
    (hdom : ∀ x ∈ Y, ∀ i : ℕ, G.domain x i ∈ 𝓝 (T.symm^[i] x))
    {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) (h1 : -s < a + η) (h2 : τ - η ≤ -s)
    (hθ : 0 ≤ θ) (hθ' : 3 * θ < s) : CenterPatch μ T m := by
  refine ⟨Y, fun x => B * C x, s - 3 * θ, H.patch, hfull,
    measurable_const.mul H.distortion_meas, sub_pos.mpr hθ', ?_⟩
  intro l z hz
  let x₀ := T^[l] z
  have hinside : ∀ᶠ y in 𝓝 z, ∀ i ∈ Iic (2*l), T.symm^[i] (T^[l] y) ∈ G.domain x₀ i := by
    rw [eventually_all_finite (finite_Iic (2*l))]
    intro i _
    exact (((hi.iterate i).comp (hT.iterate l)).continuousAt (x := z)).eventually
      (hdom x₀ hz i)
  obtain ⟨O, hO, ho, hzo⟩ := _root_.mem_nhds_iff.mp hinside
  let f := fun x : X => (G.read x₀ l x).2.1
  have hleft := (show Function.LeftInverse T.symm T from T.symm_apply_apply).iterate l
  have hm (x : X) (hx : x ∈ O) : x ∈ G.domain x₀ l := by
    simpa only [hleft x] using hO hx l (mem_Iic.mpr (by omega))
  have hB := zero_lt_one.trans_le H.size
  have hC := hB.trans_le (H.distortion x₀)
  refine ⟨O, f, B * scale θ l, ho, hzo, ?_, ?_, mul_pos hB (scale_pos _ _), ?_⟩
  · have hL : LipschitzOnWith ⟨C x₀ * scale θ l, (mul_pos hC (scale_pos _ _)).le⟩ f O := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      refine le_trans ?_ (H.read_bound x₀ hz l x (hm x hx) y (hm y hy))
      rw [Prod.dist_eq, Prod.dist_eq]
      exact le_max_of_le_right (le_max_left _ _)
    exact hL.continuousOn
  · intro x hx
    have h := H.image x₀ hz l (hm x hx)
    rw [hK, mem_closedBall, dist_zero_right] at h
    exact (norm_fst_le _).trans ((norm_snd_le _).trans h)
  intro x hx y hy
  have h := H.center_midpoint P hs hsr h1 h2 hθ hz (T^[l] x) (T^[l] y) l (fun i h => hO hx i (mem_Iic.mpr h))
    (fun i h => hO hy i (mem_Iic.mpr h))
  rw [two_mul, Function.iterate_add_apply, Function.iterate_add_apply, hleft x, hleft y] at h
  rw [neg_sub]
  exact h

end MovingChart
end LedrappierYoung
