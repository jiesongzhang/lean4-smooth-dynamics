import PesinBridge.DCenter
import CenterFromFlag
import TheoremBBridge.FactorComparison

/-!
# Center graphs from local slopes and geometric flags

The same pushforward probability is used throughout. The strict gain
from the C¹ argument makes the fastest entropy strictly smaller than a.
The flag identities come from the independent Ledrappier–Young library.
The projection bound comes from the factor entropy comparison and a
local inclusion of plaques. The two KS values are needed only downstairs.
This result is conditional on both sets of geometric inputs.
-/

open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold MeasureTheory ENNReal NNReal
open SmoothDynamics.Pesin RenormalisationCLT.Pesin SmoothDynamics.GraphDimension
open SmoothDynamics.GraphPacking

namespace InvariantGraphs

open ErgodicTheory.Entropy SmoothDynamics.LocalDimension LedrappierYoung
open DOscillation CenterProjective ExampleVertical ExampleProjective

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I(k) M]
    [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)]
    [CompactSpace M] [ConnectedSpace M] {α t a c : ℝ}
    [MetricSpace N] [ChartedSpace E(d) N] [IsManifold I(d) ∞ N] [RiemannianBundle R(d,N)]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
    [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
    {proj : N → M} {φ : M → N}

variable {Z W : Type} [MetricSpace Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {arc : M → ℝ → M} {line : M → Z} {G : Set M} {R : ℝ} {params : SlopeConstants}

variable {ν : Measure N} [IsProbabilityMeasure ν] {B L : ℕ → Label N}
  {χ ρ : ℕ → ℝ} {s : ℝ}

set_option maxHeartbeats 3200000 in
theorem center_graph_from_geometry (f : C1PlusHolderDiffeo I(k) M α) (F : N ≃ N)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ)
    (ht : 0 < t) (hta : t < a)
    (hg : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(k) f x ∩ Ici t) a)
    (hvol : μ ≪ (μH[(k : ℝ)] : Measure M))
    (hF : ContMDiff I(d) I(d) 1 F) (hFi : ContMDiff I(d) I(d) 1 F.symm)
    (hp : ContMDiff I(d) I(k) 1 proj) (hm : Continuous φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hc : 0 < c) (hcut : a - c < t)
    (hang : ∀ x y, dist (line x) (line y) ≤ dist (φ x) (φ y))
    (hline : Continuous line) (harc : Continuous (fun q : M × ℝ => arc q.1 q.2))
    (hG : MeasurableSet G) (hR : 0 < R)
    (patch : CenterArc.Patch μ f.toHomeomorph.toEquiv arc line G W)
    (horb : ∀ᵐ x ∂μ, Nonempty (CenterOrbit d k W f.toHomeomorph.toEquiv F proj φ
      arc line G t a c params R x))
    (hdim : k = 3) (hν : ν = μ.map φ)
    (Gf : GeometricBound.Geometry ν F L 3 χ)
    (Gb : GeometricBound.Geometry ν F.symm B 2 ρ)
    (hn : ∀ i : ℕ, 1 ≤ i → i < 3 → (L (i+1)).alg ≤ (L i).alg)
    (hn' : (B 2).alg ≤ (B 1).alg)
    (hsep : 2 * c < a) (hs : 0 < s)
    (h₁ : χ 1 = a) (h₂ : χ 2 = a - c) (h₃ : χ 3 = c)
    (hρ₁ : 0 < ρ 1) (hρ : ρ 2 = s)
    (hfac : Function.Semiconj proj F f)
    (hbase : ksEntropy μ f = ((a + c : ℝ) : EReal))
    (hback : ksEntropy μ f.toHomeomorph.toEquiv.symm = (s : EReal))
    (A : Label M) (ho : ObservationData μ f A a) (P : N → Set M)
    (hproject : ∀ᵐ z ∂ν, ∀ᶠ w in 𝓝[{w | (L 2).l w = (L 2).l z}] z, proj w ∈ P z)
    (hconst : ∀ᵐ z ∂ν, {y | A.l y = A.l (proj z)} ∈ 𝓝[P z] (proj z))
    (hmult : ∀ i : ℕ, 1 ≤ i → i < 3 → ∀ u v : ℝ,
      (∀ᵐ y ∂ν, Exact ((L i).law ν y) u) →
      (∀ᵐ y ∂ν, Exact ((L (i+1)).law ν y) v) → v - u ≤ 1)
    (hsingle : ∃ S : Set N, (∀ᵐ y ∂ν, y ∈ S) ∧ InjOn (B 1).l S)
    (hprod : ∀ u v : ℝ, (∀ᵐ y ∂ν, Exact ((L 3).law ν y) u) →
      (∀ᵐ y ∂ν, Exact ((B 2).law ν y) v) → ∀ᵐ y ∂ν, HasLocalDimension ν y (u + v)) :
    let h := flagEntropy ν F L 1
    let D := 3 + ((a - c)⁻¹ - a⁻¹) * (a - h)
    ENNReal.ofReal 3 < lowerHD ν ∧ ENNReal.ofReal (3 + c/a) ≤ lowerBoxDim (range φ) ∧
    (∀ᵐ x ∂μ, Tendsto (fun r => Real.log (arcOsc f.toHomeomorph.toEquiv t line x r) /
      Real.log r) (𝓝[>] 0) (𝓝 (1 - c/a))) ∧
    c ≤ h ∧ h < a ∧ Exact ν D ∧ 3 < D ∧ D ≤ 3 + c / a ∧
      (D = 3 + c / a ↔ h = c) ∧
      ∃ u v : ℝ, (∀ᵐ y ∂ν, Exact ((L 1).law ν y) u) ∧
        (∀ᵐ y ∂ν, Exact ((L 2).law ν y) v) ∧ (h = c ↔ v - u = 1) := by
  obtain ⟨gain,box,lim⟩ := theoremD_of_slope_comparisons f F μ he ht hta hg hvol
    hF hFi hp hm hφ hid hc (by linarith) hcut hang hline harc hG hR patch horb
  have hdim' : (k : ℝ) = 3 := by simp [hdim]
  rw [hdim',← hν] at gain
  rw [hdim'] at box
  have hmp : MeasurePreserving φ μ ν := ⟨hm.measurable,hν.symm⟩
  have hErg : Ergodic F ν := hmp.ergodic_of_ergodic_semiconj he hF.continuous.measurable hφ
  have hπ : MeasurePreserving proj ν μ := by
    refine ⟨hp.continuous.measurable,?_⟩
    rw [hν,Measure.map_map hp.continuous.measurable hm.measurable,
      show proj ∘ φ = id from funext hid,Measure.map_id]
  have hks : ksEntropy ν F = ((a + c : ℝ) : EReal) := by
    rw [← hbase]
    exact le_antisymm
      (ksEntropy_le_of_isFactorMap ⟨hmp,hErg.measurable,hφ.comp_eq⟩
        he.toMeasurePreserving hErg.toMeasurePreserving)
      (ksEntropy_le_of_isFactorMap ⟨hπ,he.measurable,hfac.comp_eq⟩
        hErg.toMeasurePreserving he.toMeasurePreserving)
  have hksi : ksEntropy ν F.symm = (s : EReal) := by
    let g := f.toHomeomorph.toEquiv
    have h₀ : MeasurePreserving g.symm μ μ := MeasurePreserving.symm
      ⟨g,he.measurable,f.toHomeomorph.symm.continuous.measurable⟩ he.toMeasurePreserving
    have h₁' : MeasurePreserving F.symm ν ν := MeasurePreserving.symm
      ⟨F,hErg.measurable,hFi.continuous.measurable⟩ hErg.toMeasurePreserving
    have hφ' : Function.Semiconj φ g.symm F.symm := by
      intro x
      apply F.injective
      rw [← hφ,F.apply_symm_apply]
      exact congrArg φ (g.apply_symm_apply x)
    have hf' : Function.Semiconj proj F.symm g.symm := by
      intro z
      apply g.injective
      rw [g.apply_symm_apply]
      exact (hfac (F.symm z)).symm.trans (congrArg proj (F.apply_symm_apply z))
    rw [← hback]
    exact le_antisymm
      (ksEntropy_le_of_isFactorMap ⟨hmp,h₁'.measurable,hφ'.comp_eq⟩ h₀ h₁')
      (ksEntropy_le_of_isFactorMap ⟨hπ,h₀.measurable,hf'.comp_eq⟩ h₁' h₀)
  have hproj : flagEntropy ν F L 2 ≤ a := by
    have ho' : ObservationData ν F (L 2) (flagEntropy ν F L 2) := by
      simp only [flagEntropy,dimProfile,ite_eq_right (by decide : (2:ℕ) ≠ 0)]
      exact Gf.observations hErg (by decide) 2 (by decide) (by decide)
    have hmass := SmoothDynamics.ConditionalPlaques.ae_projected_mass_pos (b := A.l) (L 2).meas hp.continuous hproject hconst
    have hh := ObservationData.factor_le hErg.toMeasurePreserving he.toMeasurePreserving
      hπ hfac ho' ho (hks.trans_ne (EReal.coe_ne_top _)) hmass
    rwa [hks,hbase,sub_self,add_zero] at hh
  exact ⟨gain,box,lim,Center.center_exact_of_geometry Gf Gb hErg hn hn' hc hsep hs
    h₁ h₂ h₃ hρ₁ hρ hks hksi hproj hmult hsingle hprod gain⟩

end InvariantGraphs
