import PesinBridge.ExampleCat
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Dynamics.Ergodic.Action.OfMinimal
import Mathlib.MeasureTheory.Measure.ContinuousPreimage

/-!
# Haar probability for the hyperbolic toral base

Each positive iterate of the cat map is ergodic. An invariant set has
the same symmetric difference in measure with its translates by the
parameters `t` and `t / lam` on the expanding line. Continuity at zero
then yields almost invariance under that entire line. Its density and
ergodicity of Haar translations give the zero-one law.
-/

open Set MeasureTheory Filter
open scoped Topology symmDiff

namespace InvariantGraphs.ExampleCat
noncomputable section

/-- Product of the canonical length measures on two circles of period one. -/
def haar : Measure X := volume

instance : haar.IsAddHaarMeasure :=
  inferInstanceAs (Measure.IsAddHaarMeasure
    ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)))

instance : IsProbabilityMeasure haar := by
  refine ⟨?_⟩
  change ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)) univ = 1
  rw [← univ_prod_univ, Measure.prod_prod, UnitAddCircle.measure_univ, mul_one]

private def catHom : X →+ X where
  toFun := T
  map_zero' := T_zero
  map_add' x y := by
    apply Prod.ext <;> simp only [T, Equiv.coe_fn_mk, Prod.fst_add, Prod.snd_add] <;> abel

/-- The cat automorphism preserves every Haar measure on the torus. -/
theorem measurePreserving_T (μ : Measure X) [μ.IsAddHaarMeasure] :
    MeasurePreserving T μ μ :=
  AddMonoidHom.measurePreserving (f := catHom) continuous_T T.surjective rfl

private theorem expanding_zero {a : ℝ} (ha : 1 < a) {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {g : ℝ → Y} {y : Y} (h : Tendsto g (𝓝 0) (𝓝 y)) (he : ∀ t, g (a*t) = g t) (t : ℝ) :
    g t = y := by
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have hlim : Tendsto (fun n : ℕ => a⁻¹ ^ n * t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_pos.mpr ha₀).le (inv_lt_one_of_one_lt₀ ha)).mul_const t
  have hit (n : ℕ) : g (a⁻¹ ^ n * t) = g t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← he, pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ha₀.ne', one_mul, ih]
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr (fun n => (hit n).symm)) (h.comp hlim)

private theorem ergodic_of_expansion {μ : Measure X} [μ.IsAddHaarMeasure]
    {f : X → X} (hf : MeasurePreserving f μ μ) {a : ℝ} (ha : 1 < a)
    (he : ∀ t x, f (E t x) = E (a*t) (f x)) : Ergodic f μ := by
  have trans (G : Type) [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
      (ν : Measure G) [SFinite ν] [ν.IsAddLeftInvariant] : ErgodicVAdd G G ν := inferInstance
  let : ErgodicVAdd X X μ := trans X μ
  refine Ergodic.of_preimage_eq hf fun s hs hi => ?_
  refine aeconst_of_dense_setOfPred_preimage_vadd_ae hs.nullMeasurableSet
    ((dense_orbit 0).mono ?_)
  rintro _ ⟨t, rfl⟩
  rw [mem_ofPred, ← measure_symmDiff_eq_zero_iff]
  have hE (u : ℝ) : (E u 0 + ·) = E u := by
    funext x
    ext <;> simp [E,add_comm]
  change μ (((E t 0 + ·) ⁻¹' s) ∆ s) = 0
  rw [hE]
  have hp (u : ℝ) : MeasurePreserving (E u) μ μ :=
    (hE u) ▸ measurePreserving_add_left μ (E u 0)
  let F : C(X × X, X) := ⟨fun z => z.1 + z.2, continuous_add⟩
  have ht := tendsto_measure_symmDiff_preimage_nhds_zero
    ((F.curry.continuous.comp (continuous_orbit 0)).tendsto 0)
    (.of_forall fun u => measurePreserving_add_left μ (E u 0))
    (measurePreserving_add_left μ (E 0 0)) hs.nullMeasurableSet (measure_ne_top _ _)
  change Tendsto (fun u => μ (((E u 0 + ·) ⁻¹' s) ∆ ((E 0 0 + ·) ⁻¹' s))) (𝓝 0) (𝓝 0) at ht
  have hid : E 0 = id := funext E_zero
  simp only [hE] at ht
  rw [hid,preimage_id] at ht
  refine expanding_zero ha ht (fun u => ?_) t
  have hu := ((hp (a*u)).measurable hs).symmDiff hs
  have hc : E (a*u) ∘ f = f ∘ E u := funext fun x => (he u x).symm
  rw [← hf.measure_preimage hu.nullMeasurableSet, preimage_symmDiff, ← preimage_comp,
    hc, preimage_comp, hi]

/-- The canonical Haar probability is ergodic for the cat automorphism. -/
theorem ergodic_T : Ergodic T haar :=
  ergodic_of_expansion (measurePreserving_T haar) one_lt_lam T_E

/-- In fact the cat automorphism is totally ergodic. -/
theorem ergodic_T_iterate {n : ℕ} (hn : 0 < n) : Ergodic T^[n] haar := by
  refine ergodic_of_expansion ((measurePreserving_T haar).iterate n)
    (one_lt_pow₀ one_lt_lam hn.ne') ?_
  intro t x
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, T_E, Function.iterate_succ_apply', pow_succ', mul_assoc]

end
end InvariantGraphs.ExampleCat
