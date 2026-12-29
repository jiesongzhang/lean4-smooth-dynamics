import TheoremDRegularity

/-!
# Negative center exponents

Reverse the order of the three invariant lines for the inverse map.
Their one-step expansions are inverse to the forward expansions at
the preimage. The center graph and the unoriented center observable
are unchanged. All radii in this version are taken along stable arcs.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory ENNReal NNReal
open RenormalisationCLT.Pesin InvariantGraphs InvariantGraphs.DOscillation
open InvariantGraphs.LedrappierYoung SmoothDynamics.GraphPacking
open ProjectiveBundle

variable {M N : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    [ConnectedSpace M] [IsRiemannianManifold I(3) M]
    [MetricSpace N] [ChartedSpace E(5) N]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [IsManifold I(5) ∞ N]
    [RiemannianBundle TX(5,N)] [IsContMDiffRiemannianBundle I(5) ∞ E(5) TX(5,N)]
    [IsRiemannianManifold I(5) N]
    {J : ∀ x : M, TangentSpace I(3) x → N} {proj : N → M}
    {μ : Measure M} [IsProbabilityMeasure μ] {β t : ℝ}

open InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open LedrappierYoung.StrongArc

namespace ProjectiveModel

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Q : SmoothFrame 3 M W)
    {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

variable [FiniteDimensional ℝ W] {arc : M → ℝ → M} {G : Set M}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option maxHeartbeats 1400000 in
omit [CompactSpace M] [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    [ConnectedSpace M] [IsRiemannianManifold I(3) M] [IsProbabilityMeasure μ] in
theorem reverse_lines
    (f : M ≃ₘ^2⟮I(3), I(3)⟯ M) (he : Ergodic f μ)
    (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (hs : ∀ x, lineExpansion 3 f (L 0) x < lineExpansion 3 f (L 1) x)
    (hc : lineExponent 3 μ f (L 1) < 0)
    (ha : lineExponent 3 μ f (L 0) < 2 * lineExponent 3 μ f (L 1))
    (hu : ∀ x, lineExpansion 3 f (L 0) x < 1)
    (hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x) :
    let V := fun i : Fin 3 => L i.rev
    Ergodic f.symm μ ∧
    (∀ i, InvariantTangentLine 3 f.symm (V i)) ∧
    (∀ x, lineExpansion 3 f.symm (V 0) x < lineExpansion 3 f.symm (V 1) x) ∧
    0 < lineExponent 3 μ f.symm (V 1) ∧
    2 * lineExponent 3 μ f.symm (V 1) < lineExponent 3 μ f.symm (V 2) ∧
    (∀ x, 1 < lineExpansion 3 f.symm (V 2) x) ∧
    (∀ x, lineExpansion 3 f.symm (V 1) x < lineExpansion 3 f.symm (V 2) x) ∧
    |lineExponent 3 μ f (L 0)| = lineExponent 3 μ f.symm (V 2) ∧
    |lineExponent 3 μ f (L 1)| = lineExponent 3 μ f.symm (V 1) := by
  let V := fun i : Fin 3 => L i.rev
  have h₁ : ContMDiff I(3) I(3) 1 f := f.contMDiff.of_le (by decide)
  have h₂ : ContMDiff I(3) I(3) 1 f.symm := f.symm.contMDiff.of_le (by decide)
  have hiL (i) : InvariantTangentLine 3 f.symm (V i) :=
    (hL i.rev).inverse (T := f.toEquiv) h₁ h₂
  have hx (i : Fin 3) (x : M) : lineExpansion 3 f.symm (L i) (f x) =
      (lineExpansion 3 f (L i) x)⁻¹ :=
    (hL i).expansion_inverse (T := f.toEquiv) h₁ h₂ x
  have hp (i : Fin 3) (x : M) : 0 < lineExpansion 3 f (L i) x :=
    (hL i).expansion_pos (T := f.toEquiv) h₁ h₂ x
  have hs' (x) : lineExpansion 3 f.symm (V 0) x < lineExpansion 3 f.symm (V 1) x := by
    obtain ⟨y, rfl⟩ := f.surjective x
    change lineExpansion 3 f.symm (L 2) (f y) < lineExpansion 3 f.symm (L 1) (f y)
    rw [hx, hx]
    exact (inv_lt_inv₀ (hp 2 y) (hp 1 y)).mpr (hsep y)
  have hu' (x) : 1 < lineExpansion 3 f.symm (V 2) x := by
    obtain ⟨y, rfl⟩ := f.surjective x
    change 1 < lineExpansion 3 f.symm (L 0) (f y)
    rw [hx]
    simpa using (inv_lt_inv₀ zero_lt_one (hp 0 y)).mpr (hu y)
  have hsep' (x) : lineExpansion 3 f.symm (V 1) x < lineExpansion 3 f.symm (V 2) x := by
    obtain ⟨y, rfl⟩ := f.surjective x
    change lineExpansion 3 f.symm (L 1) (f y) < lineExpansion 3 f.symm (L 0) (f y)
    rw [hx, hx]
    exact (inv_lt_inv₀ (hp 1 y) (hp 0 y)).mpr (hs y)
  have hex (i : Fin 3) : lineExponent 3 μ f.symm (L i) = -lineExponent 3 μ f (L i) :=
    (hL i).exponent_inverse (C1PlusHolderDiffeo.ofContMDiffTwo f) he
  have hci : 0 < lineExponent 3 μ f.symm (V 1) := by
    change 0 < lineExponent 3 μ f.symm (L 1)
    rw [hex]
    exact neg_pos.mpr hc
  have hai : 2 * lineExponent 3 μ f.symm (V 1) < lineExponent 3 μ f.symm (V 2) := by
    change 2 * lineExponent 3 μ f.symm (L 1) < lineExponent 3 μ f.symm (L 0)
    rw [hex, hex]
    linarith
  have hei : Ergodic f.symm μ := Ergodic.symm (e := f.toHomeomorph.toMeasurableEquiv) he
  have hs₀ : lineExponent 3 μ f (L 0) < 0 := by linarith
  exact ⟨hei, hiL, hs', hci, hai, hu', hsep', (abs_of_neg hs₀).trans (hex 0).symm,
    (abs_of_neg hc).trans (hex 1).symm⟩

set_option maxHeartbeats 2600000 in
/-- The two rates used in the formula are the absolute values of
the original stable and center exponents. -/
theorem theoremD_negative_endpoint
    (P : ProjectiveModel 5 3 2 proj J) (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
    (he : Ergodic f μ) (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (hs : ∀ x, lineExpansion 3 f (L 0) x < lineExpansion 3 f (L 1) x)
    (hc : lineExponent 3 μ f (L 1) < 0)
    (ha : lineExponent 3 μ f (L 0) < 2 * lineExponent 3 μ f (L 1))
    (hu : ∀ x, lineExpansion 3 f (L 0) x < 1)
    (hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x)
    (C : ArcParameter f.symm.toEquiv arc) (h : UnitSpeed 3 C (L 0))
    (B : BackwardBlock f.symm.toEquiv (lineExpansion 3 f.symm (L 1)) G)
    (harc : Continuous (fun q : M × ℝ => arc q.1 q.2)) (hG : MeasurableSet G)
    (patch : CenterArc.Patch μ f.symm.toEquiv arc (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1)) G Y) :
    let φ := graph (f := f.toEquiv) J (hL 1)
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff
        (P.bundle.graph_continuous (f := f.toEquiv) (hL 1)).measurable.aemeasurable).mpr
        inferInstance
    let a := |lineExponent 3 μ f (L 0)|
    let c := |lineExponent 3 μ f (L 1)|
    ENNReal.ofReal 3 < lowerHD (μ.map φ) ∧
      ENNReal.ofReal (3 + c/a) ≤ lowerBoxDim (range φ) ∧
      (∀ t : ℝ, c < t → t < a → ∀ᵐ x ∂μ, Tendsto
        (fun r => Real.log (arcOsc f.symm.toEquiv t (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1)) x r) / Real.log r)
        (𝓝[>] 0) (𝓝 (1 - c/a))) := by
  obtain ⟨hei, hiL, hs', hci, hai, hu', hsep', he₁, he₂⟩ :=
    reverse_lines f he hL hs hc ha hu hsep
  have hres := P.theoremD_endpoint Q f.symm hei hv hiL hs' hci hai hu' hsep'
    C h B harc hG patch
  rw [he₁, he₂]
  exact hres

variable [ConnectedSpace N]

set_option maxHeartbeats 2600000 in
/-- The two rates used in the formula are the absolute values of
the original stable and center exponents. -/
theorem theoremD_negative
    (P : ProjectiveModel 5 3 2 proj J) (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
    (hf : IsContMDiffHolder I(3) I(3) 2 β f) (hb : 0 < β) (hb' : β ≤ 1)
    (he : Ergodic f μ) (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (hs : ∀ x, lineExpansion 3 f (L 0) x < lineExpansion 3 f (L 1) x)
    (hc : lineExponent 3 μ f (L 1) < 0)
    (ha : lineExponent 3 μ f (L 0) < 2 * lineExponent 3 μ f (L 1))
    (hu : ∀ x, lineExpansion 3 f (L 0) x < 1)
    (hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x)
    (C : ArcParameter f.symm.toEquiv arc) (h : UnitSpeed 3 C (L 0))
    (B : BackwardBlock f.symm.toEquiv (lineExpansion 3 f.symm (L 1)) G)
    (harc : Continuous (fun q : M × ℝ => arc q.1 q.2)) (hG : MeasurableSet G)
    (patch : CenterArc.Patch μ f.symm.toEquiv arc (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1)) G Y) :
    let φ := graph (f := f.toEquiv) J (hL 1)
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff
        (P.bundle.graph_continuous (f := f.toEquiv) (hL 1)).measurable.aemeasurable).mpr
        inferInstance
    let a := |lineExponent 3 μ f (L 0)|
    let c := |lineExponent 3 μ f (L 1)|
    ENNReal.ofReal 3 < lowerHD (μ.map φ) ∧
      ENNReal.ofReal (3 + c/a) ≤ lowerBoxDim (range φ) ∧
      (∀ t : ℝ, c < t → t < a → ∀ᵐ x ∂μ, Tendsto
        (fun r => Real.log (arcOsc f.symm.toEquiv t (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1)) x r) / Real.log r)
        (𝓝[>] 0) (𝓝 (1 - c/a))) ∧
      StrictCenterResult (μ.map φ) (P.one.diffeo f.symm).toHomeomorph.toMeasurableEquiv a c ∧
      IntrinsicCenterLaw (μ.map φ) (P.one.diffeo f.symm).toEquiv a c := by
  obtain ⟨hei, hiL, hs', hci, hai, hu', hsep', he₁, he₂⟩ :=
    reverse_lines f he hL hs hc ha hu hsep
  have hinv : ChartHolder 5 (P.one.diffeo f.symm) β :=
    (P.chart_holder f hf hb hb').inverse (T := (P.one.diffeo f).toHomeomorph.toMeasurableEquiv)
      (P.one.diffeo f).contMDiff (P.one.diffeo f).symm.contMDiff
  have hres := P.theoremD_of_chart Q f.symm hinv hb' hei hv hiL hs' hci hai hu' hsep'
    C h B harc hG patch
  rw [he₁, he₂]
  exact hres

end ProjectiveModel
end
end LedrappierYoung.Vertical
