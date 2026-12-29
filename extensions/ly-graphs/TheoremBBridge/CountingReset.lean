import TheoremBBridge.CountingDirection
import LedrappierYoung.Reset

/-!
# Recovering an initial segment of a countable history

Retain a finite transition code and one extra bit marking a recurrent
symbol. A return in the terminal portion of a long word fixes a starting
symbol from which the earlier portion is decoded. On a positive subset
of any prescribed positive patch the onset is uniform.
-/

open MeasureTheory Filter Set LedrappierYoung
open SmoothDynamics.Subordinate SmoothDynamicsErgodic

namespace InvariantGraphs.TwoSided.Counting

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} {T : X ≃ X}

theorem positive_member (hs : 0 < μ S) (U : ℕ → Set X)
    (hc : ∀ᵐ x ∂μ, x ∈ S → ∃ n, x ∈ U n) : ∃ n, 0 < μ (S ∩ U n) := by
  by_contra! h
  have he : μ (⋃ n, S ∩ U n) = 0 :=
    measure_iUnion_null fun n => le_antisymm (h n) bot_le
  apply hs.ne'
  exact measure_mono_null_ae (by
    filter_upwards [hc] with x hx hxS
    obtain ⟨n, hn⟩ := hx hxS
    exact mem_iUnion.mpr ⟨n, hxS, hn⟩) he

variable [IsProbabilityMeasure μ]

private theorem uniform_return (hi : Ergodic T.symm μ) (hS : MeasurableSet S)
    (hs : 0 < μ S) {E : Set X} (hE : MeasurableSet E) (he : 0 < μ E) :
    ∃ D : Set X, D ⊆ S ∧ MeasurableSet D ∧ 0 < μ D ∧
      ∀ᶠ n : ℕ in atTop, ∀ x ∈ D, ∃ j : ℕ, n / 4 ≤ j ∧ j ≤ n ∧ T.symm^[j] x ∈ E := by
  let U (k : ℕ) := ⋂ n ≥ k, ⋃ j : ℕ, ⋃ (_ : n / 4 ≤ j), ⋃ (_ : j ≤ n), T.symm^[j] ⁻¹' E
  have hm (k : ℕ) : MeasurableSet (U k) :=
    .iInter fun _ => .iInter fun _ => .iUnion fun j => .iUnion fun _ => .iUnion fun _ =>
      hi.measurable.iterate j hE
  have hc : ∀ᵐ x ∂μ, x ∈ S → ∃ k, x ∈ U k := by
    filter_upwards [ReturnWindow.ae_hit hi hE he] with x hx _
    obtain ⟨k, hk⟩ := eventually_atTop.mp
      (tendsto_natCast_atTop_atTop.eventually (hx (1/4) 1 (by norm_num) (by norm_num)))
    refine ⟨k, mem_iInter₂.mpr fun n hn => ?_⟩
    obtain ⟨j, hj, hj', hmem⟩ := hk n hn
    rw [one_mul] at hj'
    have h₁ : n < 4 * j := by
      have : (n : ℝ) < 4 * j := by linarith only [hj]
      exact_mod_cast this
    have h₂ := Nat.cast_lt.mp hj'
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨by omega, mem_iUnion.mpr ⟨h₂.le, hmem⟩⟩⟩
  obtain ⟨k, hk⟩ := positive_member hs U hc
  refine ⟨S ∩ U k, inter_subset_left, hS.inter (hm k), hk, ?_⟩
  filter_upwards [eventually_ge_atTop k] with n hn x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp (mem_iInter₂.mp hx.2 n hn)
  obtain ⟨h₁, h₂, hmem⟩ := mem_iUnion₂.mp hj
  exact ⟨j, h₁, h₂, hmem⟩

variable {I : Type} [MeasurableSpace I] [StandardBorelSpace I] [Countable I] {w : X → I}

/-- A finite code for a countable observable with bounded branching.
Full histories agree almost everywhere. For finite words a quarter of
the length can be decoded uniformly after passing to a positive subset. -/
theorem finite_history (ht : Measurable T) (hi : Ergodic T.symm μ)
    (hw : Measurable w) (hb : BoundedBranches T w) (hS : MeasurableSet S) (hs : 0 < μ S) :
    ∃ p : Block X,
      (∀ x y, past T w x = past T w y → past T p.read x = past T p.read y) ∧
      (∃ V : Set X, MeasurableSet V ∧ (∀ᵐ x ∂μ, x ∈ V) ∧
        ∀ x ∈ V, ∀ y, past T p.read x = past T p.read y → past T w x = past T w y) ∧
      ∃ D : Set X, D ⊆ S ∧ MeasurableSet D ∧ 0 < μ D ∧
        ∀ᶠ n : ℕ in atTop, ∀ x ∈ D, ∀ y, Names T.symm p.read n x y →
          Names T.symm w (n / 4) x y := by
  classical
  obtain ⟨B, hstep, hsame, V, hV, hv, hr⟩ := hb.finite_past ht hi hw
  have hi₀ : ∃ i, 0 < μ (w ⁻¹' {i}) := by
    by_contra! h
    have hzero := measure_iUnion_null (μ := μ) fun i => le_antisymm (h i) bot_le
    have hfull : (⋃ i, w ⁻¹' {i}) = univ :=
      eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr ⟨w x, rfl⟩
    rw [hfull, measure_univ] at hzero
    exact one_ne_zero hzero
  obtain ⟨i, hpos⟩ := hi₀
  let flag (j : I) := if j = i then true else false
  let F : Block X := ⟨Bool, inferInstance, inferInstance, inferInstance, flag ∘ w,
    (measurable_of_countable flag).comp hw⟩
  obtain ⟨D, hD, hm, hd, hret⟩ := uniform_return hi hS hs (hw (measurableSet_singleton i)) hpos
  refine ⟨B.pair F, fun x y h => funext fun j =>
    Prod.ext (congrFun (hsame x y h) j) (congrArg flag (congrFun h j)),
    ⟨V, hV, hv, fun x hx y he => hr x hx y (funext fun j => congrArg Prod.fst (congrFun he j))⟩,
    D, hD, hm, hd, ?_⟩
  filter_upwards [hret] with n hn x hx y he
  obtain ⟨j, hj, hjn, hxi⟩ := hn x hx
  have hstart : w (T.symm^[j] x) = w (T.symm^[j] y) := by
    have hf : flag (w (T.symm^[j] x)) = flag (w (T.symm^[j] y)) := congrArg Prod.snd (he j hjn)
    rw [show w (T.symm^[j] x) = i from hxi] at hf ⊢
    by_contra hne
    simp [flag, Ne.symm hne] at hf
  intro k hk
  refine Nat.decreasingInduction' (motive := fun m =>
    w (T.symm^[m] x) = w (T.symm^[m] y)) ?_ (hk.trans hj) hstart
  intro m _ hm heq
  have hh := hstep _ _ heq
  simp only [Function.iterate_succ_apply', Equiv.apply_symm_apply] at hh
  exact hh.mp (congrArg Prod.fst (he m (by omega)))

end InvariantGraphs.TwoSided.Counting
