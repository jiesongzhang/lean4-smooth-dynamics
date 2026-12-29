import TheoremBBridge.ExampleRate
import TheoremBBridge.ExampleHaarLeaf

/-!
# The threshold for containment of the entire fast leaf

The small backward segment of a pair in the base is forced into the
expanding line. On that line the upper power estimate gives the needed
backward decay below the selected exponent. At the endpoint, and up to
the base exponent, arbitrarily close witnesses prevent containment.
-/

open Filter Set Topology Real
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective

namespace LedrappierYoung.CatModel
noncomputable section

variable {x y : X} {τ : ℝ}

theorem tail_on_line (hτ : 0 ≤ τ) (hy : y ∈ FastLeaf T τ x) :
    ∃ (n : ℕ) (t : ℝ), |t| < 1 ∧ T.symm^[n] y = E t (T.symm^[n] x) := by
  obtain ⟨s,hs,C,_,h⟩ := hy
  have hp : 0 < s := hτ.trans_lt hs
  have hd : Tendsto (fun n : ℕ => C * exp (-s*n)) atTop (𝓝 0) := by
    have hm := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hp
    simpa [neg_mul] using (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm)).const_mul C
  obtain ⟨n,hn⟩ := eventually_atTop.mp (h.and (hd.eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1/10))))
  have hv (i : ℕ) : dist (T.symm^[i] (T.symm^[n] x)) (T.symm^[i] (T.symm^[n] y)) ≤ 1/10 := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    exact (hn (i+n) (Nat.le_add_left _ _)).1.trans (hn (i+n) (Nat.le_add_left _ _)).2
  obtain ⟨t,ht,ht'⟩ := segment_of_past hv
  refine ⟨n,t,?_,ht.symm⟩
  have h₀ := hv 0
  simp only [Function.iterate_zero_apply] at h₀
  linarith

theorem fast_subset_line (hτ : 0 ≤ τ) (hy : y ∈ FastLeaf T τ x) :
    ∃ u : ℝ, E u x = y := by
  obtain ⟨n,t,_,he⟩ := tail_on_line hτ hy
  refine ⟨t / exp (-log lam * n), ?_⟩
  apply T.symm.injective.iterate n
  rw [inverse_E_iterate, div_mul_cancel₀ _ (exp_pos _).ne', he]

theorem line_eq_fast (hτ : 0 ≤ τ) (hl : τ < log lam) (x : X) :
    FastLeaf T τ x = range (fun u => E u x) := by
  refine Set.ext fun y => ⟨fun hy => fast_subset_line hτ hy, ?_⟩
  rintro ⟨u,rfl⟩
  exact line_fast hl x u

private theorem fast_of_past {Z : Type} [MetricSpace Z] (F : Z ≃ Z) (x y : Z) (n : ℕ)
    (h : F.symm^[n] y ∈ FastLeaf F τ (F.symm^[n] x)) : y ∈ FastLeaf F τ x := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih
    have hh : F (F.symm^[n+1] y) ∈ F '' FastLeaf F τ (F.symm^[n+1] x) :=
      mem_image_of_mem F h
    rw [fast_shift, Function.iterate_succ_apply', Function.iterate_succ_apply',
      F.apply_symm_apply, F.apply_symm_apply] at hh
    exact hh

variable {a b c : ℝ} {F : X × Plane ≃ₜ X × Plane} {g : X → X × Plane}

/-- The threshold depends on the graph even though the two vertical
spectra coincide. Below the threshold the statement gives containment. -/
theorem fast_threshold (h : GraphProperties F g a b c)
    (hτ : 0 ≤ τ) (hl : τ < log lam) (x : X) :
    g '' FastLeaf T τ x ⊆ FastLeaf F.toEquiv τ (g x) ↔ τ < log c := by
  constructor
  · exact fun hs => lt_of_not_ge (fun ht => nonsaturation h ht hl x hs)
  intro hc
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨n,t,ht,he⟩ := tail_on_line hτ hy
  apply fast_of_past F.toEquiv _ _ n
  change F.symm^[n] (g y) ∈ FastLeaf F.toEquiv τ (F.symm^[n] (g x))
  rw [backward_graph h, backward_graph h, he]
  exact subcritical h _ hc ht

end
end LedrappierYoung.CatModel
