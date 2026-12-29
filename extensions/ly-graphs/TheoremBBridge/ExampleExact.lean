import TheoremBBridge.ExampleConditionalRate
import TheoremBBridge.ExampleCylinders
import TheoremBBridge.ExampleStableTransfer
import TheoremBBridge.ExampleExactLimit
import TheoremBBridge.ExampleGain

/-!
# The exact dimension of the two projective graph measures

The shorter fine cylinder and the longer base cylinder have the same
order of magnitude in graph distance. Comparing their masses gives
an upper dimension estimate matching the loss bound. The stable
direction contributes one further dimension by a local volume estimate.
-/

open Filter Real Set MeasureTheory
open scoped Topology ENNReal NNReal
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open RenormalisationCLT.Pesin

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c t τ r : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane}

open SmoothDynamics.ConditionalCylinder SmoothDynamics.ConditionalPlaques
open SmoothDynamics.GrowthTransport

private theorem combine {K R L M N A D U V : ℝ}
    (hK : 0 < K) (hR : 0 < R) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (h : L ≤ D * U) (he : N = M * U) (ht : (K * R) * D ≤ A * V) :
    R * L * M ≤ (A / K) * V * N := by
  calc
    R * L * M ≤ R * (D * U) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hR.le) hM
    _ = ((K * R) * D / K) * N := by
      rw [he]
      field_simp
    _ ≤ (A * V / K) * N := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ht hK.le) hN
    _ = _ := by ring

private theorem radius_tendsto {K s θ : ℝ} (hK : 0 < K) (hs : 0 < s) (hθ : 0 < θ) :
    Tendsto (fun n : ℕ => K * exp (-(s*θ)*n)) atTop (𝓝[>] 0) := by
  have hm := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (mul_pos hs hθ)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun _ => mul_pos hK (exp_pos _)⟩
  simpa only [neg_mul,Function.comp_def,mul_zero] using
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm)).const_mul K

theorem graph_exact (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (hτ : log c < τ) (hτa : τ < log lam)
    [IsProbabilityMeasure (haar.map (sectionMap i c))]
    (hr : HasFastEntropy (haar.map (sectionMap i c)) F.toEquiv τ r)
    (hr₀ : 0 ≤ r) (hr' : r < log lam) :
    InvariantGraphs.LedrappierYoung.Exact (haar.map (sectionMap i c))
      (2 + (1 / log c - 1 / log lam) * (log lam - r)) := by
  have hd := selected_gain h hc hl hτ hτa hr hr'
  obtain ⟨t,ht,hlt⟩ := exists_between hτa
  have ht₀ := ((log_pos hc).trans hτ).trans ht
  obtain ⟨P,B,mB,hB,q,p,hgen,_,hq,heq⟩ := sharp_cut h hc hl hτ ht hlt hr
  have hlim := cylinder_limits h ht₀ hlt p hq hgen heq
  have hshift := shifted_mass h hq
  obtain ⟨C,hC,he⟩ := stable_transfer h hc ht₀ hlt p
  have hsec : Function.LeftInverse Prod.fst (sectionMap i c) := h.right_inverse
  have hemb := h.continuous.measurable.measurableEmbedding hsec.injective
  refine exact_of_ball_lower (log_pos hc) (hτ.trans hτa) hr₀ hr' hd ?_
  intro s ε hs hu hε
  obtain ⟨K,hK,hpair⟩ := pair_estimate h hc hl hτ ht₀ p hq hs hu hε
  have hθ := exponent_mem hc hl
  apply hemb.ae_map_iff.mpr
  filter_upwards [hlim,hshift,he,hpair] with x hx hx' ht' hp
  obtain ⟨A,hA,hmeasure⟩ := ht'
  refine ⟨C*K,A/K,mul_pos hC hK,div_pos hA hK,_,_,hx.1,hx.2,?_⟩
  filter_upwards [hp,(radius_tendsto hK hs hθ.1).eventually hmeasure] with n hn hm
  let m := ⌊exponent c * n⌋₊
  have hmn : m ≤ n := by
    apply Nat.floor_le_of_le
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hθ.2.le
  have hcyl := combine hK (exp_pos _) measureReal_nonneg measureReal_nonneg
    hn (hx' m n hmn) hm
  rw [mul_assoc (exp (-(s * (log c / log lam)) * n)) (exp (-ε * n)),mul_assoc C K]
  exact hcyl

end
end LedrappierYoung.CatModel
