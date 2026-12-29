import TheoremBBridge.FamilyPower
import InvariantGraphs.Projection

/-!
# Backward orbits of Fourier sections

At each center every sufficiently slow cutoff allows all partners on
the expanding line. For larger cutoffs a single arbitrarily close pair
exhibits failure at all such rates, including the endpoint.
-/

open Set Filter Topology Real Manifold
open scoped ContDiff Manifold
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open InvariantGraphs.ExampleVertical
open LedrappierYoung.CatModel

namespace LedrappierYoung.Fourier
noncomputable section

variable {c τ : ℝ} {F : X × Plane ≃ₜ X × Plane} {g : X → X × Plane}

theorem past {d : Data} (hi : ∀ x, F (g x) = g (base d.A x)) (n : ℕ) (x : X) :
    F.symm^[n] (g x) = g ((base d.A).symm^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    apply F.injective
    rw [F.apply_symm_apply,hi,Homeomorph.apply_symm_apply]

theorem close_pair (d : Data) (i : Bool) (hc : 1 < c) (hl : c < d.l)
    (hi : ∀ x, F (lift d i c x) = lift d i c (base d.A x)) (x : X)
    {r : ℝ} (hr : 0 < r) :
    ∃ t, |t| < r ∧ dist (orbit d.v t x) x < r ∧
      ∀ τ, log c ≤ τ → lift d i c (orbit d.v t x) ∉ FastLeaf F.toEquiv τ (lift d i c x) := by
  obtain ⟨B,hB,hg⟩ := patch d i hc
  obtain ⟨L,hL,hv⟩ := orbit_bound d.v
  obtain ⟨δ,hδ,h⟩ := scalar_backward_separation hc hl (base_orbit d) (val_invariant d hc)
    (forcing_lip d) pi_pos.le (scalarWitness d hc hl) (min r (r/L))
    (lt_min hr (div_pos hr hL))
  obtain ⟨t,ht,hsep⟩ := h x
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht
  refine ⟨t,ht₁,(hv _ _).trans_lt ((lt_div_iff₀' hL).mp ht₂),?_⟩
  rintro τ hτ ⟨s,hs,C,_,he⟩
  obtain ⟨n,hn,hn'⟩ := (he.and (scalar_no_fast (zero_lt_one.trans hc) hδ hsep s
    (hτ.trans_lt hs) (B*C))).exists
  change dist (F.symm^[n] (lift d i c x))
    (F.symm^[n] (lift d i c (orbit d.v t x))) ≤ C * exp (-s * n) at hn
  rw [past (d := d) hi, past (d := d) hi,dist_comm] at hn
  rw [mul_assoc] at hn'
  exact hn'.not_ge ((hg _ _).1.trans (mul_le_mul_of_nonneg_left hn (zero_le_one.trans hB)))

theorem slow_pair (d : Data) (i : Bool) (hc : 1 < c) (hl : c < d.l)
    (hi : ∀ x, F (lift d i c x) = lift d i c (base d.A x))
    (hτ : τ < log c) (x : X) (t : ℝ) :
    lift d i c (orbit d.v t x) ∈ FastLeaf F.toEquiv τ (lift d i c x) := by
  obtain ⟨B,hB,hg⟩ := patch d i hc
  have hB' := zero_lt_one.trans_le hB
  obtain ⟨L,hL,hv⟩ := orbit_bound d.v
  obtain ⟨C,hC,hhi⟩ := ScalarExample.graph_holder hc hl (base_orbit d)
    (forcing_bound d.k) (forcing_lip d) pi_pos.le
  have hp := zero_lt_one.trans d.expanding
  have hp' := log_pos d.expanding
  refine ⟨log c,hτ,max (L*|t|) (B*(C*|t| ^ ratio d c)),le_max_of_le_left (by positivity),
    Eventually.of_forall fun n => ?_⟩
  change dist (F.symm^[n] (lift d i c x)) (F.symm^[n] (lift d i c (orbit d.v t x))) ≤ _
  erw [dist_comm,past (d := d) hi,past (d := d) hi,
    inverse_iterate_action hp (base_orbit d)]
  have he : (d.l⁻¹ ^ n) ^ ratio d c = exp (-log c * n) := by
    rw [rpow_def_of_pos (by positivity), log_pow, log_inv, ratio]
    congr 1
    field_simp
  have he' : d.l⁻¹ ^ n ≤ exp (-log c * n) := by
    rw [← he]
    simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < d.l⁻¹ ^ n)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ d.expanding.le)) (ratio_mem d hc hl).2.le
  refine (hg _ _).2.trans (max_le ?_ ?_)
  · refine (hv _ _).trans ?_
    rw [abs_mul,abs_of_pos (by positivity : 0 < d.l⁻¹ ^ n),mul_comm (d.l⁻¹ ^ n),← mul_assoc]
    exact mul_le_mul (le_max_left _ _) he' (by positivity) (le_max_of_le_left (by positivity))
  · refine (mul_le_mul_of_nonneg_left (hhi _ _) hB'.le).trans ?_
    change B * (C * _ ^ ratio d c) ≤ _
    rw [abs_mul,abs_of_pos (by positivity : 0 < d.l⁻¹ ^ n),
      mul_comm (d.l⁻¹ ^ n),Real.mul_rpow (abs_nonneg _) (by positivity),he,← mul_assoc C,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le

end
end LedrappierYoung.Fourier
