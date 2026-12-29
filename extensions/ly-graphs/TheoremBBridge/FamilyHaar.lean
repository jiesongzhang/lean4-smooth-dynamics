import TheoremBBridge.FamilyTorus
import TheoremBBridge.FamilyDense
import TheoremBBridge.ExampleHaar

/-!
# Total ergodicity of the §6 toral automorphisms

For a set invariant under a positive iterate, the Haar measure of its symmetric
difference with a translate along the eigenline is unchanged when we divide the
translation parameter by the expansion of the iterate. Continuity at zero and
density of the eigenline imply the Haar zero-one law.
-/

open Set MeasureTheory Filter
open scoped Topology symmDiff
open InvariantGraphs.ExampleCat

namespace LedrappierYoung.Fourier
noncomputable section

/-- Every integral toral automorphism preserves Haar measure. -/
theorem measurePreserving_base (A : ToralGL) (μ : Measure X) [μ.IsAddHaarMeasure] :
    MeasurePreserving (base A) μ μ := by
  let f : X →+ X :=
    { toFun := base A
      map_zero' := base_zero A
      map_add' := by
        intro x y
        apply Prod.ext <;> simp only [base_apply,act,Prod.fst_add,Prod.snd_add,smul_add] <;> abel }
  exact AddMonoidHom.measurePreserving (f := f) (base A).continuous (base A).surjective rfl

private theorem ergodic_of_dense_line {μ : Measure X} [μ.IsAddHaarMeasure]
    {f : X → X} (hf : MeasurePreserving f μ μ) {a : ℝ} (ha : 1 < a) {v : Vec}
    (hd : DenseRange (fun t => orbit v t 0)) (hc : Continuous (fun t => orbit v t 0))
    (he : ∀ t x, f (orbit v t x) = orbit v (a*t) (f x)) :
    Ergodic f μ := by
  have trans (G : Type) [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
      (ν : Measure G) [SFinite ν] [ν.IsAddLeftInvariant] : ErgodicVAdd G G ν := inferInstance
  let : ErgodicVAdd X X μ := trans X μ
  refine Ergodic.of_preimage_eq hf fun s hs hi => ?_
  refine aeconst_of_dense_setOfPred_preimage_vadd_ae hs.nullMeasurableSet (hd.mono ?_)
  rintro _ ⟨t,rfl⟩
  rw [mem_ofPred, ← measure_symmDiff_eq_zero_iff]
  have htr (u : ℝ) : (orbit v u 0 + ·) = orbit v u := by
    funext x
    ext <;> simp [orbit,add_comm]
  change μ (((orbit v t 0 + ·) ⁻¹' s) ∆ s) = 0
  rw [htr]
  have hp (u : ℝ) : MeasurePreserving (orbit v u) μ μ :=
    (htr u) ▸ measurePreserving_add_left μ (orbit v u 0)
  let F : C(X × X, X) := ⟨fun z => z.1 + z.2, continuous_add⟩
  have ht := tendsto_measure_symmDiff_preimage_nhds_zero
    ((F.curry.continuous.comp hc).tendsto 0)
    (.of_forall fun u => measurePreserving_add_left μ (orbit v u 0))
    (measurePreserving_add_left μ (orbit v 0 0)) hs.nullMeasurableSet (measure_ne_top _ _)
  change Tendsto (fun u => μ (((orbit v u 0 + ·) ⁻¹' s) ∆ ((orbit v 0 0 + ·) ⁻¹' s)))
    (𝓝 0) (𝓝 0) at ht
  have hid : orbit v 0 = id := funext (orbit_zero v)
  simp only [htr] at ht
  rw [hid,preimage_id] at ht
  have hscale (u : ℝ) :
      μ ((orbit v (a*u) ⁻¹' s) ∆ s) = μ ((orbit v u ⁻¹' s) ∆ s) := by
    have hu := ((hp (a*u)).measurable hs).symmDiff hs
    have hcomp : orbit v (a*u) ∘ f = f ∘ orbit v u := funext fun x => (he u x).symm
    rw [← hf.measure_preimage hu.nullMeasurableSet, preimage_symmDiff, ← preimage_comp,
      hcomp, preimage_comp, hi]
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have hlim : Tendsto (fun m : ℕ => a⁻¹ ^ m * t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_pos.mpr ha₀).le (inv_lt_one_of_one_lt₀ ha)).mul_const t
  have hit (m : ℕ) :
      μ ((orbit v (a⁻¹ ^ m * t) ⁻¹' s) ∆ s) = μ ((orbit v t ⁻¹' s) ∆ s) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← hscale, pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ha₀.ne', one_mul, ih]
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr (fun m => (hit m).symm)) (ht.comp hlim)

/-- Every positive iterate is ergodic for the canonical Haar probability. -/
theorem ergodic_iterate (d : Data) {n : ℕ} (hn : 0 < n) :
    Ergodic ((base d.A)^[n]) haar := by
  refine ergodic_of_dense_line ((measurePreserving_base d.A haar).iterate n)
    (one_lt_pow₀ d.expanding hn.ne') (dense_orbit d 0) (continuous_orbit d.v 0) ?_
  intro t x
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, base_orbit, Function.iterate_succ_apply',
      pow_succ', mul_assoc]

/-- Haar ergodicity of the given toral automorphism. -/
theorem ergodic_base (d : Data) : Ergodic (base d.A) haar :=
  ergodic_of_dense_line (measurePreserving_base d.A haar) d.expanding
    (dense_orbit d 0) (continuous_orbit d.v 0) (base_orbit d)

end
end LedrappierYoung.Fourier
