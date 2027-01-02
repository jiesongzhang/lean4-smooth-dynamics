module

public import Mathlib

@[expose] public section

/-!
# A several-variable Weierstrass argument

The parameter of the cap chain includes all endpoint coordinates.
The one-variable limit theorem on a disk would only give holomorphy
along curves. We estimate differences of Fréchet derivatives by the
Schwarz lemma on balls, and pass to the limit on a smaller open ball.
-/

noncomputable section

open Metric Filter Topology

namespace Billiards.Optics.CRow

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]

theorem schwarz_diff {f g : E → G} {x : E} {R M : ℝ} (hR : 0 < R)
    (hf : ∀ y ∈ ball x R, DifferentiableAt ℂ f y)
    (hg : ∀ y ∈ ball x R, DifferentiableAt ℂ g y)
    (hb : ∀ y ∈ ball x R, ‖f y - g y‖ ≤ M) :
    ‖fderiv ℂ f x - fderiv ℂ g x‖ ≤ 2*M/R := by
  have hx : x ∈ ball x R := mem_ball_self hR
  have hd : DifferentiableOn ℂ (f-g) (ball x R) :=
    fun y hy => ((hf y hy).sub (hg y hy)).differentiableWithinAt
  have hm : Set.MapsTo (f-g) (ball x R) (closedBall ((f-g) x) (2*M)) := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm]
    simp only [Pi.sub_apply]
    linarith [norm_sub_le (f y - g y) (f x - g x), hb y hy, hb x hx]
  have ht := Complex.norm_fderiv_le_div_of_mapsTo_ball hd hm hR
  rw [((hf x hx).hasFDerivAt.sub (hg x hx).hasFDerivAt).fderiv] at ht
  exact ht

variable [CompleteSpace G]

theorem local_weierstrass {f : ℕ → E → G} {g : E → G} {x : E}
    {D : Set E} (hD : D ∈ 𝓝 x)
    (hf : ∀ n, ∀ y ∈ D, DifferentiableAt ℂ (f n) y)
    (hu : UniformCauchySeqOn f atTop D)
    (hl : ∀ y ∈ D, Tendsto (fun n => f n y) atTop (𝓝 (g y))) :
    DifferentiableAt ℂ g x := by
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp hD
  let A := ball x (R/2)
  have inner (y : E) (hy : y ∈ A) : ball y (R/2) ⊆ D := by
    intro z hz
    apply hb
    rw [mem_ball] at hz ⊢
    change dist y x < R/2 at hy
    linarith [dist_triangle z y x]
  have sub : A ⊆ D := fun y hy => inner y hy (mem_ball_self (by positivity))
  let F : ℕ → E → E →L[ℂ] G := fun n => fderiv ℂ (f n)
  have hc : UniformCauchySeqOn F atTop A := by
    rw [Metric.uniformCauchySeqOn_iff] at hu ⊢
    intro ε hε
    obtain ⟨k,hk⟩ := hu (ε*R/8) (by positivity)
    refine ⟨k,fun n hn m hm y hy => ?_⟩
    rw [dist_eq_norm]
    have he : ∀ z ∈ ball y (R/2), ‖f n z - f m z‖ ≤ ε*R/8 := by
      intro z hz
      rw [← dist_eq_norm]
      exact (hk n hn m hm z (inner y hy hz)).le
    refine (schwarz_diff (by positivity) (fun z hz => hf n z (inner y hy hz))
      (fun z hz => hf m z (inner y hy hz)) he).trans_lt ?_
    rw [div_lt_iff₀ (by positivity : 0 < R/2)]
    nlinarith
  have hp : ∀ y, ∃ p : E →L[ℂ] G, y ∈ A → Tendsto (fun n => F n y) atTop (𝓝 p) := by
    intro y
    by_cases hy : y ∈ A
    · have hcy : CauchySeq (fun n => F n y) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨k,hk⟩ := Metric.uniformCauchySeqOn_iff.mp hc ε hε
        exact ⟨k,fun n hn m hm => hk n hn m hm y hy⟩
      obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hcy
      exact ⟨p,fun _ => hp⟩
    · exact ⟨0,fun h => (hy h).elim⟩
  choose p hp using hp
  have ht := hc.tendstoUniformlyOn_of_tendsto hp
  exact (hasFDerivAt_of_tendstoUniformlyOn (show IsOpen A from isOpen_ball) ht
    (fun n y hy => (hf n y (sub hy)).hasFDerivAt) (fun y hy => hl y (sub hy))
    (show x ∈ A from mem_ball_self (by positivity))).differentiableAt

end Billiards.Optics.CRow
