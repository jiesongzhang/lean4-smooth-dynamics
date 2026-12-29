import PesinBridge.DArcEstimates
import PesinBridge.DSlopeError

/-!
# From local slope recurrences to the two strong-arc estimates

The stable coordinate in the second estimate is indexed into the past.
The factor q in the first estimate describes the backward decay on a
chosen center block. It need not hold at all points of the base.
-/

open Filter InvariantGraphs.SlopeSum

namespace InvariantGraphs.DOscillation

variable {X Z : Type} [MetricSpace X] [MetricSpace Z]
    {f : X ≃ X} {arc : X → ℝ → X} {φ : X → Z} {t R : ℝ}
    {G : Set X} {x : X} {U V : ℕ → ℝ}

structure SlopeConstants where
  L : ℝ
  C : ℝ
  D : ℝ
  q : ℝ
  θ : ℝ
  hL : 0 < L
  hC : 0 ≤ C
  hD : 0 ≤ D
  hq : 0 ≤ q
  hqlt : q < 1
  hθ : 0 ≤ θ
  hθlt : θ < 1

noncomputable def SlopeConstants.error (k : SlopeConstants) := lowerB k.L k.D k.θ k.C k.q

theorem SlopeConstants.error_nonneg (k : SlopeConstants) : 0 ≤ k.error := by
  exact (lowerB_pos k.hL k.hD k.hθlt k.hC k.hqlt).le

/-- The estimates here involve just one step of slope evolution at a time. -/
structure SlopeComparisons (f : X ≃ X) (t : ℝ) (φ : X → Z) (arc : X → ℝ → X)
    (G : Set X) (k : SlopeConstants) (R : ℝ) (x : X) (U V : ℕ → ℝ) : Prop where
  start : U 0 / V 0 = 1
  pullback : ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, f^[n] x ∈ G →
    ∀ s : ℝ, |s| < R →
      let y := f.symm^[n] (arc (f^[n] x) s)
      let P := fun i => U i / V i
      y ∈ leafBall f t (A / U n) x ∧ k.θ ^ n ≤ P n ∧
      ∃ d w a : ℕ → ℝ, (∀ i < n, |d i| = P (i+1) / P i) ∧
      (∀ i < n, |w (i+1) - d i * w i| ≤
        k.C * |s| * (P (i+1) / P n) * k.q ^ (n-1-i)) ∧
      (∀ i < n, |a (i+1)| ≤ k.θ * |a i| + k.D * |s|) ∧
      |a 0| ≤ k.L * dist (φ x) (φ y) ∧ |w 0| ≤ k.L * dist (φ x) (φ y) ∧
      dist (φ (f^[n] x)) (φ (arc (f^[n] x) s)) ≤ k.L * (|s| + |a n| + |w n|)
  small : ∃ M η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, f^[n] x ∈ G →
    ∀ r : ℝ, 0 < r → r * U n ≤ η → ∀ y ∈ leafBall f t r x,
      let P := fun i => U i / V i
      ∃ d w a : ℕ → ℝ, (∀ i < n, |d i| = P (i+1) / P i) ∧
      (∀ i < n, |w (i+1) - d i * w i| ≤ k.C * (P (i+1) / P i) * r * U i) ∧
      |w n| ≤ M ∧ (∀ i, |a i| ≤ M) ∧
      (∀ i, |a i| ≤ k.θ * |a (i+1)| + k.D * r) ∧
      dist (φ x) (φ y) ≤ k.L * (r + |a 0| + |w 0|)

theorem SlopeComparisons.estimates {k : SlopeConstants}
    (h : SlopeComparisons f t φ arc G k R x U V)
    (hu : ∀ i, 0 < U i) (hv : ∀ i, 0 < V i) :
    ArcEstimates f t φ arc G k.error R x U V := by
  constructor
  · obtain ⟨A,hA,hp⟩ := h.pullback
    refine ⟨A,lowerK k.L,hA,lowerK_pos k.hL,?_⟩
    filter_upwards [hp] with n hn hn' s hs
    obtain ⟨hy,ht,d,w,a,hd,he,ha,ha₀,hw₀,hcmp⟩ := hn hn' s hs
    exact ⟨hy,distance_lower hu hv (fun _ => rfl) h.start hd k.hC k.hq k.hqlt he
      k.hθ k.hθlt k.hD ha ht k.hL.le ha₀ hw₀ hcmp⟩
  · obtain ⟨M,η,hη,hp⟩ := h.small
    refine ⟨upperK k.L k.D k.θ M k.C,η,upperK_pos k.hL k.hD k.hθlt,hη,?_⟩
    filter_upwards [hp] with n hn hn' r hr hsmall y hy
    obtain ⟨d,w,a,hd,he,hw,hb,ha,hcmp⟩ := hn hn' r hr hsmall y hy
    exact distance_upper hu hv (fun _ => rfl) h.start hd he hw k.hθ k.hθlt k.hD hr.le
      hb ha k.hL.le hcmp

end InvariantGraphs.DOscillation
