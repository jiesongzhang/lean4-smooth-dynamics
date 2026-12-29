import LedrappierYoung.TrackingDelay
import LedrappierYoung.FastDistinction

/-!
# Changing the cutoff in a gap

The chart radius of a Lyapunov block need not be bounded below. An
exponentially fast pair eventually stays in the charts based at its
first point. Applying local control on that tail suffices for the
global statements about the pair. The exceptional set concerns only
the first point.
-/

open Filter MeasureTheory Metric Set SmoothDynamics.FastLeaves

namespace LedrappierYoung.Recurrent

variable {X : Type} [MetricSpace X] {T : X ≃ X} {x y : X}
    {τ t a b f s C D : ℝ}

theorem mem_of_shift (N : ℕ)
    (h : T.symm^[N] y ∈ leaf T τ (T.symm^[N] x)) : y ∈ leaf T τ x := by
  induction N with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mem_symm_apply_iff] at h
    exact ih h

/-- A strict loss in the requested rate absorbs the error term. -/
theorem mem_of_control (h : BackwardControl T x y D a b f C)
    (hc : 1 ≤ C) (ha : t < a) (hf : a ≤ f) : y ∈ leaf T t x := by
  have hc' := zero_le_one.trans hc
  refine mem_iff_exp_bound.mpr ⟨a, ha, C * (dist x y + 1), by positivity, ?_⟩
  refine .of_forall fun n => (h.ambient n).trans ?_
  have he : scale (-f) n ≤ scale (-a) n :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg hf) (Nat.cast_nonneg _))
  rw [mul_comm (-a), mul_assoc]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hc').trans_eq
    (by unfold scale; ring)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {m : ℕ}

/-- Turn estimates on local chords into estimates on a tail of
every fast pair. In the two-point test the second point does not
need to be regular. -/
theorem LocalControl.on_tail (H : LocalControl μ T m τ a b f τ) :
    ∀ᵐ x ∂μ, ∀ y ∈ leaf T τ x, ∃ (N : ℕ) (D C : ℝ), 0 ≤ D ∧ 1 ≤ C ∧
      BackwardControl T (T.symm^[N] x) (T.symm^[N] y) D a b f C := by
  obtain ⟨Y, ρ, _, hY, hv, _, hp, hj, control⟩ := H
  filter_upwards [hY] with x hx y hy
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_dist_lt hy (hp x)
    (R := fun n => ρ (T.symm^[n] x)) (.of_forall fun n => by
      rw [mul_comm (-τ)]
      exact radius_past hp hj x n))
  let u := T.symm^[N] x
  let v := T.symm^[N] y
  have hu : u ∈ Y := by
    unfold u
    clear hN
    induction N with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← hv, T.apply_symm_apply]
      exact ih
  have htrack : Tracks T ρ u v := by
    intro n
    unfold u v
    simp only [← Function.iterate_add_apply]
    exact (hN _ (Nat.le_add_left _ _)).le
  have hz : MeasurableSet ({u, v} : Set X) := (measurableSet_singleton v).insert u
  have hboth : ∀ w ∈ ({u, v} : Set X), Tracks T ρ u w := by
    intro w hw
    rcases mem_insert_iff.mp hw with rfl | h
    · intro n
      rw [dist_self]
      exact (hp _).le
    · rwa [mem_singleton_iff.mp h]
  obtain ⟨p, L, _, _, _, hL, h⟩ := control {u, v} (fun _ => u)
    (fun z w => z = u ∧ w = v) hz measurable_const (fun _ _ => hu)
    hboth (fun _ _ _ _ _ => rfl) (by
      rintro _ _ _ _ ⟨rfl, rfl⟩
      exact leaf_shift hy N)
  exact ⟨N, _, _, dist_nonneg, hL u, h u (by simp) v (by simp) ⟨rfl, rfl⟩⟩

theorem LocalControl.improve (H : LocalControl μ T m τ a b f τ)
    (ha : t < a) (hf : a ≤ f) :
    ∀ᵐ x ∂μ, leaf T τ x ⊆ leaf T t x := by
  filter_upwards [H.on_tail] with x hx y hy
  obtain ⟨N, _, _, _, hc, h⟩ := hx y hy
  exact mem_of_shift N (mem_of_control h hc ha hf)

/-- At the fastest band the auxiliary error rate can be taken
above the global Lipschitz bound. Faster contraction forces equality. -/
theorem LocalControl.trivial (H : LocalControl μ T m τ a b f τ)
    (hτ : τ ≤ t) (hb : b ≤ t) (ht : t < f)
    (hbs : b ≤ s) (hs : s < f)
    (hlip : ∀ x y, dist (T x) (T y) ≤ Real.exp s * dist x y) :
    ∀ᵐ x ∂μ, ∀ y ∈ leaf T t x, x = y := by
  filter_upwards [H.on_tail] with x hx y hy
  obtain ⟨N, _, _, hd, hc, h⟩ := hx y (leaf_antitone hτ hy)
  have he := (h.zero_iff hc hd hb ht).mpr (leaf_shift hy N)
  exact eq_of_fast_top hlip (mem_of_shift N ((h.zero_iff hc hd hbs hs).mp he))

end LedrappierYoung.Recurrent
