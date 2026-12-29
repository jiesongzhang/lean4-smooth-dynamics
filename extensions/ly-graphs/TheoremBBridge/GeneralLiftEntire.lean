import TheoremBBridge.GeneralLiftProjection

/-!
# Global projection between fast leaves of a factor

Local invertibility in Pesin disks becomes bijectivity on the
whole leaf by backward recurrence to a set of good pairs of radii.
The threshold can be chosen anywhere inside one common gap.
-/

open Filter MeasureTheory Set Bundle Manifold Module
open scoped ContDiff Manifold
open SmoothDynamics SmoothDynamics.Pesin SmoothDynamics.Frame
open RenormalisationCLT.Pesin

namespace InvariantGraphs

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

set_option maxHeartbeats 1600000 in
/-- The base and extension have a common spectral gap, and for typical
centers every corresponding entire fast leaf projects bijectively. -/
theorem factor_bijective_fast_projection (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (ν : Measure N) [IsProbabilityMeasure ν]
    (he : Ergodic F ν) (hmp : MeasurePreserving proj ν μ)
    (hp : ContMDiff I(d) I(k) ∞ proj)
    (hs : ∀ z, Function.Surjective (mfderiv I(d) I(k) proj z)) (hd : k < d)
    (hfac : Function.Semiconj proj F f)
    (hap : 0 < a) (ha : ∀ᵐ x ∂μ, a ∈ exponentsAt I(k) f x)
    (hvert : ∀ᵐ x ∂ν, ∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj x, b < a) :
    ∃ (σ τ : ℝ) (du : ℕ), 0 < σ ∧ σ < τ ∧ τ < a ∧ 0 < du ∧
      (∀ᵐ y ∂μ, IsLeast (exponentsAt I(k) f y ∩ Ioi σ) a) ∧ ∀ᵐ x ∂ν,
      (∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj x, b < σ) ∧
      IsLeast (exponentsAt I(d) F x ∩ Ioi σ) a ∧
      ∃ (L : ImmersedLeaf I(k) M α) (P : ImmersedLeaf I(d) N β),
        L.dim = du ∧ P.dim = du ∧ FastDisk I(k) f.toHomeomorph.toEquiv τ (proj x) L ∧
        FastDisk I(d) F.toHomeomorph.toEquiv τ x P ∧ DiskProjection proj P L ∧
        BijOn proj (range P.param) (range L.param) ∧
        ∀ u ∈ Ioo σ a, FastLeaf f.toHomeomorph.toEquiv u (proj x) = range L.param ∧
          FastLeaf F.toHomeomorph.toEquiv u x = range P.param := by
  obtain ⟨σ, τ, du, hσ, hστ, hτa, hdu, hbase, hpair⟩ :=
    factor_projection_of_submersion f F μ ν he hmp hp hs hd hfac hap ha hvert
  have hf := hmp.ergodic_of_ergodic_semiconj he f.toHomeomorph.continuous.measurable hfac
  have he' : Ergodic F.toHomeomorph.toMeasurableEquiv ν := he
  have hret := ae_tube_returns (F := F.toHomeomorph.toEquiv) (f := f.toHomeomorph.toEquiv)
    he'.symm.toMeasurePreserving f.toHomeomorph.symm.continuous
    F.toHomeomorph.symm.continuous hp.continuous τ
  have hdown := ae_fastLeaf_gap_constant f μ hf hbase
  have hup := ae_fastLeaf_gap_constant F ν he (hpair.mono fun _ h => h.2.1)
  rw [max_eq_right hσ.le] at hdown hup
  obtain ⟨u, hu, hut⟩ := exists_between hστ
  refine ⟨σ, τ, du, hσ, hστ, hτa, hdu, hbase, ?_⟩
  filter_upwards [hpair, hret, hmp.quasiMeasurePreserving.ae hdown, hup] with z hz hrec h₁ h₂
  obtain ⟨hv, hl, L, P, hdim, hdim', hL, hP, hproj⟩ := hz
  refine ⟨hv, hl, L, P, hdim, hdim', hL, hP, hproj, ?_, fun t ht => ?_⟩
  · obtain ⟨R₀, hR₀, hR⟩ := hproj.tubeGood hP hL rfl
    obtain ⟨R, hR', hR''⟩ := exists_rat_btwn hR₀
    obtain ⟨r₀, hr₀, hr⟩ := hR _ hR' hR''
    obtain ⟨r, hr', hr''⟩ := exists_rat_btwn hr₀
    have hreturn := hrec R r (hr _ hr' hr'')
    have heq := h₂ u ⟨hu, hut.trans hτa⟩ τ ⟨hστ, hτa⟩
    have hmap := hproj.maps
    rw [← hP.leaf, ← hL.leaf] at hmap ⊢
    exact bijOn_fastLeaf_of_returns hfac (hσ.trans hστ).le hut heq.le hmap hR' hr' hreturn
  · exact ⟨(h₁ t ht τ ⟨hστ, hτa⟩).trans hL.leaf, (h₂ t ht τ ⟨hστ, hτa⟩).trans hP.leaf⟩

end InvariantGraphs
