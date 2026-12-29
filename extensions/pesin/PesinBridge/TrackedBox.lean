import PesinBridge.SequenceBlock
import PesinBridge.FastBoxShrink
import PesinBridge.GapHolonomy

/-!
# Uniform finite-depth estimates on a genuine compact plaque box

All constants are chosen before the individual orbit extensions. The
subbox keeps the original spectral threshold and the original plaque map.
The lower threshold s is used only to ensure that all backward points
remain in the chart balls on which the extensions agree with the dynamics.
-/

open Set Metric Bundle MeasureTheory InvariantGraphs
open scoped ContDiff Manifold
open RenormalisationCLT.Pesin RenormalisationCLT.Pesin.Maldonado

namespace SmoothDynamics.Pesin.GapLinearData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} [IsFiniteMeasure μ]
  {d k du ds : ℕ} {σ a ε β t s : ℝ}
  {C : CollaredTangentAtlas I μ} {J : E ≃L[ℝ] Eu d}
  (D : GapLinearData T.toHomeomorph.toMeasurableEquiv μ
    (C.coordinates.matrixDerivative J T) σ a ε du ds)

local notation "f" => T.toHomeomorph.toEquiv

/-- Every given positive fast box contains a positive subbox on which
all pairs from a single plaque admit the same tracking constants. The
Jacobian bound for the model comparisons is independent of the center,
the length and the choice of the two parameters. -/
theorem exists_tube_tracked_box_of_bound {A : ℝ} (hA : 0 < A)
    (hT : IsC1PlusHolder I I β T)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hs : ε / (β / 2) + ε ≤ s) (hst : s < t)
    (ha : max 0 (σ + ε) < a - ε) (hgap : max 0 (σ + ε) < s - ε)
    (b : FastBox μ f t k du) :
    ∃ K δ J R : ℝ, 1 ≤ K ∧ 0 < δ ∧ 0 < J ∧ 0 < R ∧
      UniformPatches du ds (a - ε) (σ + ε) K δ (β / 2) (s - ε) 1 J ∧
      ∃ c : FastBox μ f t k du, c.A ⊆ b.A ∧ c.B ⊆ b.B ∧ c.D = b.D ∧
        c.π = b.π ∧ c.ρ = b.ρ ∧ c.q = b.q ∧ c.R = b.R ∧
        (∀ x ∈ c.A, ∀ u ∈ c.B, c.q (x, u) ∈ Tube f s R x) ∧
        ∀ x ∈ c.A, ∃ hx : x ∈ D.data.reg, ∃ S : GapSequence du ds (a - ε) (σ + ε) K δ,
          S.β = β / 2 ∧ D.TrackedAt ⟨x, hx⟩ S s R A := by
  obtain ⟨K, hK, hblock⟩ := D.exists_tracking_block hT hβ hβ' hs
  obtain ⟨d₀, hd₀, hpatch⟩ := exists_uniform_patches du ds hK ha hgap
  obtain ⟨δ, hδ, hδ'⟩ := exists_between hd₀
  obtain ⟨L, hL, hp⟩ := hpatch δ ⟨hδ, hδ'⟩ (β / 2) (half_pos hβ) 1 zero_le_one
  obtain ⟨R, hR, V, hV, hc, hv, hreg, hseq⟩ :=
    hblock δ hδ A hA b.A b.compactA.measurableSet b.pos
  obtain ⟨c, hA, hB, hD, hπ, hρ, hq, hr, hsmall⟩ :=
    b.shrink T.toHomeomorph.symm.continuous hV hc hv hst hR
  refine ⟨K, δ, L, R, hK, hδ, hL, hR, hp, c, hA.trans hV, hB, hD, hπ, hρ, hq, hr,
    hsmall, fun x hx => ?_⟩
  have hx' := hreg (hA hx)
  exact ⟨hx', hseq ⟨x, hx'⟩ (hA hx)⟩

/-- The unit bound for the actual backward coordinate pairs. -/
theorem exists_tube_tracked_box (hT : IsC1PlusHolder I I β T)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hs : ε / (β / 2) + ε ≤ s) (hst : s < t)
    (ha : max 0 (σ + ε) < a - ε) (hgap : max 0 (σ + ε) < s - ε)
    (b : FastBox μ f t k du) :
    ∃ K δ J R : ℝ, 1 ≤ K ∧ 0 < δ ∧ 0 < J ∧ 0 < R ∧
      UniformPatches du ds (a - ε) (σ + ε) K δ (β / 2) (s - ε) 1 J ∧
      ∃ c : FastBox μ f t k du, c.A ⊆ b.A ∧ c.B ⊆ b.B ∧ c.D = b.D ∧
        c.π = b.π ∧ c.ρ = b.ρ ∧ c.q = b.q ∧ c.R = b.R ∧
        (∀ x ∈ c.A, ∀ u ∈ c.B, c.q (x, u) ∈ Tube f s R x) ∧
        ∀ x ∈ c.A, ∃ hx : x ∈ D.data.reg, ∃ S : GapSequence du ds (a - ε) (σ + ε) K δ,
          S.β = β / 2 ∧ D.TrackedAt ⟨x, hx⟩ S s R 1 :=
  D.exists_tube_tracked_box_of_bound one_pos hT hβ hβ' hs hst ha hgap b

/-- Genuine pairs from the same plaque meet the finite-time tracking
condition at every depth with the constants of the comparison theorem. -/
theorem exists_tracked_box (hT : IsC1PlusHolder I I β T)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hs : ε / (β / 2) + ε ≤ s) (hst : s < t)
    (ha : max 0 (σ + ε) < a - ε) (hgap : max 0 (σ + ε) < s - ε)
    (b : FastBox μ f t k du) :
    ∃ K δ J R : ℝ, 1 ≤ K ∧ 0 < δ ∧ 0 < J ∧ 0 < R ∧
      UniformPatches du ds (a - ε) (σ + ε) K δ (β / 2) (s - ε) 1 J ∧
      ∃ c : FastBox μ f t k du, c.A ⊆ b.A ∧ c.B ⊆ b.B ∧ c.D = b.D ∧
        c.π = b.π ∧ c.ρ = b.ρ ∧ c.q = b.q ∧ c.R = b.R ∧
        ∀ x ∈ c.A, ∃ hx : x ∈ D.data.reg, ∃ S : GapSequence du ds (a - ε) (σ + ε) K δ,
          S.β = β / 2 ∧ D.TrackedAt ⟨x, hx⟩ S s R 1 ∧
          ∀ u ∈ c.B, ∀ w ∈ c.B, ∀ n : ℕ, S.Tracks (s - ε) 1 n
            ((D.chart ⟨x, hx⟩).symm (c.q (x, u))) ((D.chart ⟨x, hx⟩).symm (c.q (x, w))) := by
  obtain ⟨K, δ, L, R, hK, hδ, hL, hR, hp, c, hA, hB, hD, hπ, hρ, hq, hr,
      hsmall, hseq⟩ := D.exists_tube_tracked_box hT hβ hβ' hs hst ha hgap b
  refine ⟨K, δ, L, R, hK, hδ, hL, hR, hp, c, hA, hB, hD, hπ, hρ, hq, hr, ?_⟩
  intro x hx
  obtain ⟨hx', S, hb, H⟩ := hseq x hx
  exact ⟨hx', S, hb, H, fun u hu w hw n =>
    H.tracks (hsmall x hx u hu) (hsmall x hx w hw) n⟩

end SmoothDynamics.Pesin.GapLinearData
