import PesinBridge.CLengthPair
import PesinBridge.CLengthBlock
import PesinBridge.CInnerSmooth
import PesinBridge.CResult
import SmoothDynamicsErgodic.ReturnWindow

/-!
# Upper oscillation estimates at every small intrinsic radius

The rate of the largest ambient exponent controls inner radii.
A return window to a uniform block converts a chosen rate of
backward tracking on a local tube into an upper bound at all scales.
-/

open Set Filter MeasureTheory Metric Bundle Manifold
open scoped ContDiff Manifold Topology
open RenormalisationCLT.Pesin
open SmoothDynamicsErgodic.ReturnWindow

namespace InvariantGraphs

section Abstract

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X ≃ X}
    [CompactSpace Y] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {t s u θ : ℝ} {φ : X → Y}

/-- A positive block suffices, with no hypothesis of measurability on
the intrinsic radius function. -/
theorem ae_leafBall_upper_of_block (he : Ergodic f μ)
    (hu : 0 < u) (hs : 0 < s) (hθ : θ < s / u)
    (hblock : ∃ Q : Set X, MeasurableSet Q ∧ 0 < μ Q ∧ ∃ B > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ Q, ∀ y ∈ leafBall f t (Real.exp (-u * n)) (f.symm^[n] x),
        dist (φ (f.symm^[n] x)) (φ y) ≤ B * Real.exp (-s * n)) :
    ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ y ∈ leafBall f t r x, dist (φ x) (φ y) ≤ r ^ θ := by
  obtain ⟨Q,hQ,hpos,B,hB,hb⟩ := hblock
  filter_upwards [ae_hit he hQ hpos] with x hx
  have hh : Visits (fun n => f^[n] x ∈ Q) := hx
  have hmono : MonotoneOn (leafOscillation f t φ x) (Ioi 0) := by
    intro r hr r' _ h
    exact leafOscillation_le hr fun _ hy => dist_le_leafOscillation (leafBall_mono h hy)
  have hw : ∀ᶠ n : ℕ in atTop, f^[n] x ∈ Q →
      leafOscillation f t φ x (1 * Real.exp (-u * n)) ≤ B * Real.exp (-s * n) := by
    filter_upwards [hb] with n hn hn'
    have h := hn _ hn'
    have hcancel : Function.LeftInverse (⇑f.symm) (⇑f) := f.symm_apply_apply
    rw [hcancel.iterate n _] at h
    rw [one_mul]
    exact leafOscillation_le (Real.exp_pos _) h
  filter_upwards [hh.upper hmono hu hs one_pos hB hθ hw] with r hr y hy
  exact (dist_le_leafOscillation hy).trans hr.le

end Abstract

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {k : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [ConnectedSpace M] [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)]
    [IsRiemannianManifold I(k) M] {α A σ a t γ θ : ℝ}
    {N : Type*} [MetricSpace N] [CompactSpace N] {F : N ≃ N} {φ : M → N}

set_option maxHeartbeats 1200000 in
/-- Lower bound on the logarithmic oscillation exponent, in power form. -/
theorem ae_leafBall_upper (f : C1PlusHolderDiffeo I(k) M α)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ)
    (hF : Continuous F.symm) (hm : Continuous φ) (hφ : Function.Semiconj φ f F)
    (ht : 0 < t) (hs : σ < t) (ha : t < a)
    (hgap : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(k) f x ∩ Ioi σ) a)
    (haA : a ≤ A) (hmax : ∀ᵐ x ∂μ, ∀ q ∈ exponentsAt I(k) f x, q ≤ A)
    (hγ : 0 < γ)
    (hgood : ∀ s : ℝ, 0 < s → s < γ → ∀ᵐ x ∂μ, ∃ r > (0:ℝ), ∃ R > (0:ℝ),
      MapsTo φ (Tube f.toHomeomorph.toEquiv t r x) (Tube F s R (φ x)))
    (hθ : θ < γ / A) :
    ∃ θ' > θ, ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ y ∈ leafBall f.toHomeomorph.toEquiv t r x, dist (φ x) (φ y) ≤ r ^ θ' := by
  have hA := (ht.trans ha).trans_le haA
  obtain ⟨θ',hθ',hθ''⟩ := exists_between (max_lt (div_pos hγ hA) hθ)
  obtain ⟨hθp,hθl⟩ := max_lt_iff.mp hθ'
  obtain ⟨s,hs₁,hs₂⟩ := exists_between ((lt_div_iff₀ hA).mp hθ'')
  have hsp := (mul_pos hθp hA).trans hs₁
  obtain ⟨u,hu,hu'⟩ := exists_between ((lt_div_iff₀ hθp).mpr
    (by rw [mul_comm]; exact hs₁ : A * θ' < s))
  have hθu : θ' < s/u :=
    (lt_div_iff₀ (hA.trans hu)).mpr (by rw [mul_comm]; exact (lt_div_iff₀ hθp).mp hu')
  obtain ⟨v,hv,hv'⟩ := exists_between ha
  refine ⟨θ',hθl,ae_leafBall_upper_of_block (f := f.toHomeomorph.toEquiv) he
    (hA.trans hu) hsp hθu ?_⟩
  exact exists_leafBall_upper_block f.toHomeomorph.continuous
    f.toHomeomorph.symm.continuous hF hm hφ hv
    (ae_tube_contraction f μ he ht hs hgap hv hv')
    (ae_inner_boundary f μ he hmax (max_lt (hA.trans hu) hu))
    (hgood s hsp hs₂)

end InvariantGraphs
