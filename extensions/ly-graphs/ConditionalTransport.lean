import TheoremBBridge.LiftTransport

/-!
# Dimension equality implies conditional invariance for all ergodic lifts

No measurable section is assumed. Fix a fast cut in the common
interval. One jointly measurable inverse works for every increasing
subordinate label. In particular, the lifted probability is obtained
by transporting the base conditional along that inverse.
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

set_option maxHeartbeats 2400000 in
theorem conditional_invariance_of_dimension (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (ν : Measure N) [IsProbabilityMeasure ν]
    (he : Ergodic F ν) (hmp : MeasurePreserving proj ν μ)
    (hp : ContMDiff I(d) I(k) ∞ proj)
    (hs : ∀ z, Function.Surjective (mfderiv I(d) I(k) proj z)) (hd : k < d)
    (hfac : Function.Semiconj proj F f)
    (hap : 0 < a) (ha : ∀ᵐ x ∂μ, a ∈ exponentsAt I(k) f x)
    (hvert : ∀ᵐ x ∂ν, ∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj x, b < a)
    (heq : lowerHD ν = lowerHD μ) :
    let T := f.toHomeomorph.toMeasurableEquiv
    let S := F.toHomeomorph.toMeasurableEquiv
    ∃ σ, 0 < σ ∧ σ < a ∧
      (∀ᵐ z ∂ν, ∀ b ∈ verticalRates d k S.toEquiv proj z, b < σ) ∧
      ∀ t ∈ Ioo σ a, ∃ (h : ℝ) (L : N → M → N),
        HasFastEntropy μ T.toEquiv t h ∧ HasFastEntropy ν S.toEquiv t h ∧
        Measurable (Function.uncurry L) ∧
        (∀ᵐ z ∂ν, BijOn proj (FastLeaf S.toEquiv t z) (FastLeaf T.toEquiv t (proj z)) ∧
          ∀ y ∈ FastLeaf T.toEquiv t (proj z),
            L z y ∈ FastLeaf S.toEquiv t z ∧ proj (L z y) = y) ∧
        ∀ {B : Type} [MeasurableSpace B] [StandardBorelSpace B] {b : M → B},
          IncreasingSubordinate μ T.toEquiv t b →
            ∃ (D : Type) (_ : MeasurableSpace D) (_ : StandardBorelSpace D) (d : N → D),
              FastRefinement ν S.toEquiv S.toEquiv t id (b ∘ proj) d ∧
              IncreasingSubordinate ν S.toEquiv t d ∧ FiniteStep ν S.toEquiv d ∧
              stepRate ν S.toEquiv d = h ∧
              (∀ᵐ z ∂ν, (law ν d z).map proj = law μ b (proj z)) ∧
              (∀ᵐ z ∂ν, law ν d z = (law μ b (proj z)).map (L z)) := by
  let T := f.toHomeomorph.toMeasurableEquiv
  let S := F.toHomeomorph.toMeasurableEquiv
  have he' : Ergodic S ν := he
  have hf : Ergodic T μ := hmp.ergodic_of_ergodic_semiconj he' T.measurable hfac
  obtain ⟨σ, hσ, hσa, hv, hrest⟩ :=
    conditional_invariance f F μ ν he hmp hp hs hd hfac hap ha hvert
  refine ⟨σ, hσ, hσa, hv, ?_⟩
  intro t ht
  have ht₀ := hσ.trans ht.1
  obtain ⟨h, g, hb, hu, hbij, hc, hc', hbase, hup, hcmp⟩ := hrest t ht
  obtain ⟨_, P, _, hsub, _⟩ := intrinsic_cut_of_gap f hf ht₀ ht.2 hb
  obtain ⟨g₀, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g₀, hg.continuous, hg'⟩
  obtain ⟨G, hG, hG'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨G, hG.continuous, hG'⟩
  have hp' : ContMDiff I(d) I(k) 1 proj := hp.of_le (by simp)
  obtain ⟨r, hr, hr'⟩ := equal_cut_entropies (T := T) he' hmp F.holder.1 F.holder_symm.1
    f.holder.1 f.holder_symm.1 hp' (.of_forall hs) hfac
    (chartHolder_of_pesin F.holder F.β_pos F.β_le_one)
    (chartHolder_of_pesin f.holder f.β_pos f.β_le_one) ht₀ ht.2 hb hu heq
  have heq₁ : h = r :=
    (hc.2 hsub.meas hsub.increasing hsub.sub.relativeFast).2.symm.trans
      (hr.2 hsub.meas hsub.increasing hsub.sub.relativeFast).2
  obtain ⟨_, _, _, _, _, hs', _, hrate, _⟩ := hcmp.2 hsub
  have heq₂ : g = h := hrate.symm.trans
    ((hr'.2 hs'.meas hs'.increasing hs'.sub.relativeFast).2.trans heq₁.symm)
  rw [heq₂] at hup hcmp
  obtain ⟨Z, L, _, hZ, hL, hbij'⟩ :=
    measurable_leaf_inverse hp.continuous F.toHomeomorph.symm.continuous hbij
  have hl := hZ.mono hbij'
  refine ⟨h, L, hbase, hup, hL, hl, ?_⟩
  intro B mB hB b hsub'
  obtain ⟨D, mD, hD, d, hR, hd, hfin, hs, hiff⟩ := hcmp.2 hsub'
  exact ⟨D, mD, hD, d, hR, hd, hfin, hs, hiff.mp rfl,
    transport_law hmp.measurable hL hl hd (hiff.mp rfl)⟩

end LedrappierYoung
