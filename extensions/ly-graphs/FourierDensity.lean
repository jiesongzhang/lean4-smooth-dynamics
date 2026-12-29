import TheoremBBridge.FamilyUniform
import TheoremBBridge.FamilyMeasure

/-!
# The sharp approximate Hölder threshold for the Fourier examples

The concentration estimate holds even for the scalar series, with
arbitrary target center, and is uniform in the center of the base ball.
It transfers to the actual projective graph by the compact patch estimate.
-/

open Set Metric MeasureTheory Filter Real
open scoped Topology ENNReal
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open LedrappierYoung.CatModel LedrappierYoung.Oscillation

namespace LedrappierYoung.Fourier
noncomputable section

variable {c β : ℝ}

/-- A strip of vertical width of order r^β in any radius r base ball
has Haar mass bounded by a power strictly higher than two. -/
theorem scalar_concentration (d : Data) (hc : 1 < c) (hl : c < d.l) (ht : ratio d c < β)
    (M : ℝ) (hM : 0 < M) :
    ∃ s B ε : ℝ, 2 < s ∧ 0 < B ∧ 0 < ε ∧ ∀ x : X, ∀ z : ℝ, ∀ r : ℝ, 0 < r → r < ε →
      haar.real (closedBall x r ∩ value d c ⁻¹' closedBall z (M * r ^ β)) ≤ B * r ^ s := by
  obtain ⟨C,hC,hu⟩ := value_holder d hc hl
  obtain ⟨K,hK,hg⟩ := scalarWitness d hc hl
  obtain ⟨L,hL,ho⟩ := orbit_bound d.v
  have hθ := (ratio_mem d hc hl).1
  refine local_concentration regular_haar hθ
    (by positivity : 0 < K / (2*(1+L)) ^ ratio d c) hC.le
    (fun x y => by rw [Real.dist_eq]; exact hu x y) ?_ ht hM
  intro x R hR hR'
  let s := R / (2*(1+L))
  have hs : 0 < s := by unfold s; positivity
  have heq : (2*(1+L))*s = R := mul_div_cancel₀ _ (by positivity)
  have hs' : s ≤ R :=
    (le_mul_of_one_le_left hs.le (by linarith : 1 ≤ 2*(1+L))).trans_eq heq
  obtain ⟨t,ht',hval⟩ := hg x s hs (hs'.trans hR')
  refine ⟨orbit d.v t x,(ho _ _).trans ?_,?_⟩
  · linarith [mul_lt_mul_of_pos_left ht' hL]
  · rw [Real.dist_eq,div_mul_eq_mul_div,mul_div_assoc]
    unfold s at hval
    rwa [Real.div_rpow hR.le (by positivity)] at hval

theorem scalar_failure_uniform (d : Data) (hc : 1 < c) (hl : c < d.l) (ht : ratio d c < β)
    (C : ℝ) :
    TendstoUniformly (fun r x => badHolderDensity haar (value d c) x β C r)
      (fun _ => 1) (𝓝[>] 0) :=
  uniform_density_of_concentration regular_haar ((ratio_mem d hc hl).1.trans ht)
    (scalar_concentration d hc hl ht) one_pos (fun _ _ => by rw [one_mul]) C

theorem lift_failure_uniform (d : Data) (i : Bool) (hc : 1 < c) (hl : c < d.l)
    (ht : ratio d c < β) (C : ℝ) :
    TendstoUniformly (fun r x => badHolderDensity haar (lift d i c) x β C r)
      (fun _ => 1) (𝓝[>] 0) := by
  obtain ⟨B,hB,hp⟩ := patch d i hc
  exact uniform_density_of_concentration regular_haar ((ratio_mem d hc hl).1.trans ht)
    (scalar_concentration d hc hl ht) (zero_lt_one.trans_le hB)
    (fun x y => by rw [Real.dist_eq]; exact (hp x y).1) C

end
end LedrappierYoung.Fourier
