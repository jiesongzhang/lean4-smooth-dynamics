import TheoremBBridge.FamilyBaseLift
import TheoremBBridge.ExampleBaseLeaf

/-!
# The exact fast leaf of a toral automorphism

When two points converge under backward iteration, a tail of their
difference lifts to the expanding line. Applying the automorphism back
to the initial time recovers a global line parameter. Conversely every
translation along the line contracts at the full base rate.
-/

open Filter Set Topology Real
open InvariantGraphs InvariantGraphs.ExampleCat

namespace LedrappierYoung.Fourier
noncomputable section

variable {x y : X} {τ : ℝ}

theorem inverse_orbit (d : Data) (n : ℕ) (u : ℝ) (x : X) :
    (base d.A).toEquiv.symm^[n] (orbit d.v u x) =
      orbit d.v (d.l⁻¹ ^ n * u) ((base d.A).toEquiv.symm^[n] x) :=
  inverse_iterate_action (T := (base d.A).toEquiv) (E := orbit d.v)
    (zero_lt_one.trans d.expanding) (base_orbit d) n u x

theorem base_line_fast (d : Data) (hl : τ < log d.l) (x : X) (u : ℝ) :
    orbit d.v u x ∈ FastLeaf (base d.A).toEquiv τ x := by
  obtain ⟨K,hK,hb⟩ := orbit_bound d.v
  have hp := zero_lt_one.trans d.expanding
  refine ⟨log d.l,hl,K * |u|,by positivity,.of_forall fun n => ?_⟩
  rw [inverse_orbit,dist_comm]
  refine (hb _ _).trans_eq ?_
  rw [abs_mul,abs_of_pos (by positivity : 0 < d.l⁻¹ ^ n),
    show -log d.l * n = -((n:ℝ) * log d.l) by ring,
    Real.exp_neg,Real.exp_nat_mul,Real.exp_log hp,inv_pow]
  ring

theorem orbit_of_past (d : Data) (hy : Tendsto (fun n : ℕ =>
    dist ((base d.A).toEquiv.symm^[n] x) ((base d.A).toEquiv.symm^[n] y)) atTop (𝓝 0)) :
    ∃ u : ℝ, orbit d.v u x = y := by
  let T := (base d.A).toEquiv
  let z (n : ℕ) := T.symm^[n] y - T.symm^[n] x
  have hn : Tendsto (fun n => ‖z n‖) atTop (𝓝 0) := by
    refine hy.congr (fun n => ?_)
    rw [dist_comm,dist_eq_norm]
  have ht (n : ℕ) : base d.A (z (n+1)) = z n := by
    have hsub (p q : X) : T (p-q) = T p - T q := by
      change act d.A (p-q) = act d.A p - act d.A q
      apply Prod.ext <;> simp only [act,Prod.fst_sub,Prod.snd_sub,smul_sub] <;> abel
    change T (T.symm^[n+1] y - T.symm^[n+1] x) = _
    rw [hsub,Function.iterate_succ_apply',Function.iterate_succ_apply',
      T.apply_symm_apply,T.apply_symm_apply]
  obtain ⟨n,u,hu⟩ := lift_on_line d ht hn
  refine ⟨d.l ^ n * u,?_⟩
  apply (base d.A).toEquiv.symm.injective.iterate n
  rw [inverse_orbit,← mul_assoc,inv_pow,inv_mul_cancel₀
    (pow_ne_zero n (zero_lt_one.trans d.expanding).ne'),one_mul]
  have he (p : X) : orbit d.v u p = p + orbit d.v u 0 := by ext <;> simp [orbit]
  rw [he,hu]
  exact add_sub_cancel _ _

theorem base_fast_subset (d : Data) (hτ : 0 ≤ τ)
    (hy : y ∈ FastLeaf (base d.A).toEquiv τ x) : ∃ u : ℝ, orbit d.v u x = y := by
  obtain ⟨s,hs,C,_,h⟩ := hy
  have hp : 0 < s := hτ.trans_lt hs
  have hm := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hp
  have hd : Tendsto (fun n : ℕ => C * exp (-s * n)) atTop (𝓝 0) := by
    simpa [neg_mul] using (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm)).const_mul C
  exact orbit_of_past d (squeeze_zero' (.of_forall fun _ => dist_nonneg) h hd)

/-- All nonnegative cuts strictly below the expanding exponent have the
same global fast leaves, with no exceptional centers. -/
theorem base_leaf (d : Data) (hτ : 0 ≤ τ) (hl : τ < log d.l) (x : X) :
    FastLeaf (base d.A).toEquiv τ x = range (fun t => orbit d.v t x) := by
  refine Set.ext fun y => ⟨base_fast_subset d hτ,?_⟩
  rintro ⟨t,rfl⟩
  exact base_line_fast d hl x t

end
end LedrappierYoung.Fourier
