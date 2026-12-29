import TheoremBBridge.GeneralLiftEntire
import TheoremBBridge.GeneralLiftSubordinate

/-!
# Conditional invariance for ergodic lifts, Section 4

The fiber can have arbitrary conditional measures. The threshold,
leaf bijection, measurable increasing lift, existence of subordinate
partitions and intrinsic entropies all follow from the dynamics and
the vertical gap. Each partition has a common conull set on which
the atom identity holds for all pairs of points.
-/

open MeasureTheory Filter Set Manifold Bundle InvariantGraphs
open SmoothDynamics.ConditionalPlaques SmoothDynamics.Frame SmoothDynamics.Pesin
open RenormalisationCLT.Pesin
open scoped ContDiff Manifold

namespace LedrappierYoung

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [ConnectedSpace N]
  [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]
  {α β a : ℝ} {proj : N → M}

/-- Entropy comparison for every increasing subordinate base partition.
The equality tests the conditional laws on the base, without choosing
a section of the projection. -/
def LiftComparison {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (T : X ≃ᵐ X) (S : Y ≃ᵐ Y) (p : Y → X) (t h g : ℝ) : Prop :=
  g ≤ h ∧ ∀ {B : Type} [MeasurableSpace B] [StandardBorelSpace B] {b : X → B},
    IncreasingSubordinate μ T.toEquiv t b →
      ∃ (D : Type) (_ : MeasurableSpace D) (_ : StandardBorelSpace D) (d : Y → D),
        FastRefinement ν S.toEquiv S.toEquiv t id (b ∘ p) d ∧
        IncreasingSubordinate ν S.toEquiv t d ∧ FiniteStep ν S.toEquiv d ∧
        stepRate ν S.toEquiv d = g ∧
        (g = h ↔ ∀ᵐ z ∂ν, (law ν d z).map p = law μ b (p z))

set_option maxHeartbeats 1800000 in
/-- Every threshold in a common interval below the specified exponent
realizes the conditional invariance comparison. -/
theorem conditional_invariance (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (ν : Measure N) [IsProbabilityMeasure ν]
    (he : Ergodic F ν) (hmp : MeasurePreserving proj ν μ)
    (hp : ContMDiff I(d) I(k) ∞ proj)
    (hs : ∀ z, Function.Surjective (mfderiv I(d) I(k) proj z)) (hd : k < d)
    (hfac : Function.Semiconj proj F f)
    (hap : 0 < a) (ha : ∀ᵐ x ∂μ, a ∈ exponentsAt I(k) f x)
    (hvert : ∀ᵐ x ∂ν, ∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj x, b < a) :
    let T := f.toHomeomorph.toMeasurableEquiv
    let S := F.toHomeomorph.toMeasurableEquiv
    ∃ σ, 0 < σ ∧ σ < a ∧
      (∀ᵐ z ∂ν, ∀ b ∈ verticalRates d k S.toEquiv proj z, b < σ) ∧
      ∀ t ∈ Ioo σ a, ∃ h g : ℝ,
        (∀ᵐ x ∂μ, IsLeast (exponentsAt I(k) T x ∩ Ici t) a) ∧
        (∀ᵐ z ∂ν, IsLeast (exponentsAt I(d) S z ∩ Ici t) a) ∧
        (∀ᵐ z ∂ν, BijOn proj (FastLeaf S.toEquiv t z) (FastLeaf T.toEquiv t (proj z))) ∧
        CutEntropy μ T t a h ∧ CutEntropy ν S t a g ∧
        HasFastEntropy μ T.toEquiv t h ∧ HasFastEntropy ν S.toEquiv t g ∧
        LiftComparison μ ν T S proj t h g := by
  let T := f.toHomeomorph.toMeasurableEquiv
  let S := F.toHomeomorph.toMeasurableEquiv
  have he' : Ergodic S ν := he
  have hf : Ergodic T μ := hmp.ergodic_of_ergodic_semiconj he' T.measurable hfac
  obtain ⟨σ, τ, _, hσ, hστ, hτa, _, hbase, hpair⟩ :=
    factor_bijective_fast_projection f F μ ν he hmp hp hs hd hfac hap ha hvert
  refine ⟨σ, hσ, hστ.trans hτa, hpair.mono fun _ h => h.1, ?_⟩
  intro t ht
  have ht₀ := hσ.trans ht.1
  have hcut {s : Set ℝ} (h : IsLeast (s ∩ Ioi σ) a) : IsLeast (s ∩ Ici t) a :=
    ⟨⟨h.1.1, mem_Ici.mpr ht.2.le⟩, fun _ hx =>
      h.2 ⟨hx.1, mem_Ioi.mpr (ht.1.trans_le (mem_Ici.mp hx.2))⟩⟩
  have hb : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(k) f x ∩ Ici t) a := hbase.mono fun _ h => hcut h
  have hu : ∀ᵐ z ∂ν, IsLeast (exponentsAt I(d) F z ∩ Ici t) a :=
    hpair.mono fun _ h => hcut h.2.1
  have hbij : ∀ᵐ z ∂ν, BijOn proj (FastLeaf S.toEquiv t z) (FastLeaf T.toEquiv t (proj z)) := by
    filter_upwards [hpair] with z hz
    obtain ⟨L, P, _, _, _, _, _, hj, hgap⟩ := hz.2.2
    rw [← (hgap t ht).1, ← (hgap t ht).2] at hj
    exact hj
  obtain ⟨h, P, hc, hsub, he₁⟩ := intrinsic_cut_of_gap f hf ht₀ ht.2 hb
  obtain ⟨g, _, hc', _, he₂⟩ := intrinsic_cut_of_gap F he ht₀ ht.2 hu
  obtain ⟨g₀, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g₀, hg.continuous, hg'⟩
  obtain ⟨G, hG, hG'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨G, hG.continuous, hG'⟩
  obtain ⟨_, hl⟩ := smooth_lipschitz (hp.of_le (by simp) : ContMDiff I(d) I(k) 1 proj)
  have htube := ae_tube_subset_fastLeaf F ν he ht₀ ht.2 hu
  refine ⟨h, g, hb, hu, hbij, hc, hc', he₁, he₂, ?_⟩
  have hcmp := fun {B : Type} [MeasurableSpace B] [StandardBorelSpace B] {b : M → B}
      (H : IncreasingSubordinate μ T.toEquiv t b) =>
    compare_subordinate_lift (f := T) (F := S) hmp hf.toMeasurePreserving
      he'.toMeasurePreserving F.toHomeomorph.symm.continuous hl hfac ht₀ hc hc' hbij htube H
  exact ⟨(hcmp hsub).1, fun G => (hcmp G).2⟩

end LedrappierYoung
