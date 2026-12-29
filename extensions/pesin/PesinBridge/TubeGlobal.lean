import PesinBridge.TubeMeasurable
import PesinBridge.Paper

/-!
# Global bijectivity from a recurrent local inverse

All recurrence assumptions concern just one center. No exceptional set
is removed from either of its leaves. The slower cut in the same gap
turns the non-strict bound on a closed tube into strict fast membership.
-/

open Filter MeasureTheory Set SmoothDynamics.FastLeaves

namespace InvariantGraphs

variable {X N M : Type*} [MetricSpace X] [MetricSpace N] [MetricSpace M]
  {T : X ≃ X} {x y : X} {f : M ≃ M} {F : N ≃ N} {proj : N → M}
  {t u R r : ℝ} {z : N}

theorem eventually_tube (ht : 0 ≤ t) (hR : 0 < R) (h : y ∈ FastLeaf T t x) :
    ∀ᶠ n : ℕ in atTop, T.symm^[n] y ∈ Tube T t R (T.symm^[n] x) := by
  rw [fastLeaf_eq] at h
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    (eventually_dist_lt h hR (R := fun j => R * Real.exp (-t * j)) (.of_forall fun _ => le_rfl))
  filter_upwards [eventually_ge_atTop k] with n hn
  intro i
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
  refine (hk (i+n) (hn.trans (Nat.le_add_left _ _))).le.trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (Nat.le_add_right _ _)) (neg_nonpos.mpr ht))) hR.le

theorem mem_of_backward_tube (hut : u < t) (hR : 0 < R) {n : ℕ}
    (h : T.symm^[n] y ∈ Tube T t R (T.symm^[n] x)) : y ∈ FastLeaf T u x := by
  have hh : T.symm^[n] y ∈ FastLeaf T u (T.symm^[n] x) :=
    ⟨t, hut, R, hR.le, .of_forall h⟩
  rw [fastLeaf_eq] at hh ⊢
  clear h
  induction n with
  | zero => exact hh
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mem_symm_apply_iff] at hh
    exact ih hh

/-- Countably many radii suffice. No measurable choice of a chart or of
its size is required. -/
theorem ae_tube_returns [CompactSpace N] [CompactSpace M] [MeasurableSpace N] [BorelSpace N]
    {ν : Measure N} [IsFiniteMeasure ν] (hν : MeasurePreserving F.symm ν ν)
    (hf : Continuous f.symm) (hF : Continuous F.symm) (hp : Continuous proj) (t : ℝ) :
    ∀ᵐ z ∂ν, ∀ R r : ℚ, TubeGood f F proj t R r z →
      ∃ᶠ n : ℕ in atTop, TubeGood f F proj t R r (F.symm^[n] z) := by
  refine ae_all_iff.mpr fun R => ae_all_iff.mpr fun r => ?_
  exact hν.conservative.ae_mem_imp_frequently_image_mem
    (measurableSet_tubeGood hf hF hp t R r).nullMeasurableSet

/-- The factor maps the entire fast leaf bijectively to the base leaf.
Lifts of different points can use different backward return times. -/
theorem bijOn_fastLeaf_of_returns
    (hfac : Function.Semiconj proj F f) (ht : 0 ≤ t) (hut : u < t)
    (hgap : FastLeaf F u z ⊆ FastLeaf F t z)
    (hm : MapsTo proj (FastLeaf F t z) (FastLeaf f t (proj z)))
    (hR : 0 < R) (hr : 0 < r)
    (hret : ∃ᶠ n : ℕ in atTop, TubeGood f F proj t R r (F.symm^[n] z)) :
    BijOn proj (FastLeaf F t z) (FastLeaf f t (proj z)) := by
  have hi : Function.Semiconj proj F.symm f.symm :=
    hfac.inverses_right F.apply_symm_apply f.left_inv
  refine ⟨hm, ?_, ?_⟩
  · intro v hv w hw he
    obtain ⟨n, hg, hv', hw'⟩ := (hret.and_eventually
      ((eventually_tube ht hR hv).and (eventually_tube ht hR hw))).exists
    exact (F.symm.injective.iterate n) (hg.1 hv' hw' (by
      rw [hi.iterate_right n v, hi.iterate_right n w, he]))
  · intro y hy
    obtain ⟨n, hg, hy'⟩ := (hret.and_eventually (eventually_tube ht hr hy)).exists
    rw [← hi.iterate_right n z] at hy'
    obtain ⟨v, hv, he⟩ := hg.2 hy'
    refine ⟨F^[n] v, hgap (mem_of_backward_tube hut hR (n := n) ?_), ?_⟩
    · have hleft : Function.LeftInverse (⇑F.symm) (⇑F) := F.symm_apply_apply
      rwa [hleft.iterate n v]
    · have hright : Function.LeftInverse (⇑f) (⇑f.symm) := f.apply_symm_apply
      rw [hfac.iterate_right n v, he, hright.iterate n y]

end InvariantGraphs
