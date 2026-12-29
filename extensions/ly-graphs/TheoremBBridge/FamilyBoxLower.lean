import TheoremBBridge.FamilyPower
import TheoremBBridge.ExampleHolderBox

/-!
# Lower bound for the covering numbers of the Fourier graphs

A parameter interval of radius `r / (1+L)` on the expanding line stays
inside a torus ball of radius `r`. The speed bound `L` accounts for the
normalization of the eigenvector by the chosen Fourier mode.
The scalar oscillation on this interval transfers to the projective metric.
-/

open Real Set Filter Metric MeasureTheory
open scoped NNReal ENNReal Topology
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open LedrappierYoung.CatModel
open SmoothDynamics.GraphPacking

namespace LedrappierYoung.Fourier
noncomputable section

variable {c : ℝ}

/-- Every base ball contains a connected piece of the expanding line
on which the projective graph makes a uniform excursion. -/
theorem lift_excursions (d : Data) (i : Bool) (hc : 1 < c) (hl : c < d.l) :
    ∃ k > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x : X,
      Excursion (lift d i c) x r (k * r ^ ratio d c) := by
  obtain ⟨K,hK,hg⟩ := scalarWitness d hc hl
  obtain ⟨B,hB,hp⟩ := patch d i hc
  obtain ⟨L,hL,ho⟩ := orbit_bound d.v
  have hB' := zero_lt_one.trans_le hB
  refine ⟨K / (1+L) ^ ratio d c / B,by positivity,fun r hr hr' x => ?_⟩
  let s := r / (1+L)
  have hs : 0 < s := by unfold s; positivity
  have hscale : (1+L)*s = r := mul_div_cancel₀ _ (by positivity)
  have hs' : s ≤ r := (le_mul_of_one_le_left hs.le (by linarith : 1 ≤ 1+L)).trans_eq hscale
  obtain ⟨u,hu,hud⟩ := hg x s hs (hs'.trans hr')
  refine ⟨(fun v => orbit d.v v x) '' Ioo (-s) s,
    isPreconnected_Ioo.image _ (continuous_orbit d.v x).continuousOn,
    ⟨0,⟨neg_neg_of_pos hs,hs⟩,orbit_zero d.v x⟩,?_,orbit d.v u x,
    ⟨u,abs_lt.mp hu,rfl⟩,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    rw [mem_ball]
    refine (ho t x).trans_lt ((mul_lt_mul_of_pos_left (abs_lt.mpr ht) hL).trans_le ?_)
    exact (mul_le_mul_of_nonneg_right (by linarith : L ≤ 1+L) hs.le).trans_eq hscale
  · rw [div_mul_eq_mul_div,div_le_iff₀ hB',mul_comm _ B]
    refine le_trans ?_ (hud.trans (hp _ _).1)
    unfold s
    rw [Real.div_rpow hr.le (by positivity)]
    exact le_of_eq (by ring)

/-- The estimate holds even for covers with arbitrary ambient centers. -/
theorem lift_cover_lower (d : Data) (i : Bool) (hc : 1 < c) (hl : c < d.l) :
    ∃ k > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ 1 →
      k * r ^ ratio d c ≤ (minCoverCard (range (lift d i c)) r : ℝ) * r ^ 3 := by
  obtain ⟨K,hK,he⟩ := lift_excursions d i hc hl
  have hp : LipschitzWith 1 (Prod.fst : X × Plane → X) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one,one_mul,Prod.dist_eq]
    exact le_max_left _ _
  have hcont := continuous_lift d i hc
  have hinv : Function.RightInverse (lift d i c) Prod.fst := fun _ => rfl
  refine ⟨K/32,by positivity,fun r hr hr' => ?_⟩
  obtain ⟨S,hS,hcov⟩ := exists_minCover (isCompact_range hcont).totallyBounded hr
  have hm := cover_mass hcont hp hinv haar_ball_bound hr
    (show 0 ≤ K * r ^ ratio d c by positivity)
    (fun x (_ : x ∈ (univ : Set X)) => he r hr hr' x) hcov
  rw [probReal_univ,mul_one,hS,NNReal.coe_one,rpow_two] at hm
  linarith only [hm]

end
end LedrappierYoung.Fourier
