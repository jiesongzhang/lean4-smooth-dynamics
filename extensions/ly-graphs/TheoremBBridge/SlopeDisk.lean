import TheoremBBridge.SlopeBand
import TheoremBBridge.SlopeLocal
import TheoremBBridge.SlopeRadial

/-!
# One top exponent gives a one-dimensional arc chart

The top spectral gap identifies both the tangent dimension and the
tube topology. In particular, intrinsic coverage is an output, with
a radius which need not have any uniform lower bound.
-/

open Set Filter MeasureTheory Manifold Bundle Module InvariantGraphs
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport RenormalisationCLT.Pesin
open scoped Topology ContDiff

namespace LedrappierYoung

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d : ℕ} {M W : Type} [MetricSpace M] [MeasurableSpace M] [ChartedSpace E(d) M]
    [IsManifold I(d) ∞ M] [RiemannianBundle TX(d,M)]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [BorelSpace M] [CompactSpace M]
    {μ : Measure M} {T : M ≃ᵐ M} {x : M} {lam : Fin d → ℝ} {U : Set M}
    {V : ∀ y : M, Fin d → Submodule ℝ (TangentSpace I(d) y)}
    {α t : ℝ} {L : ImmersedLeaf I(d) M α}

omit [BorelSpace M] [CompactSpace M] in
theorem TangentSpectrum.disk_dim_one (H : TangentSpectrum μ T U lam V)
    (q : ∀ y : M, W ≃ₗᵢ[ℝ] TangentSpace I(d) y)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    (hx : x ∈ U) (h : FastDisk I(d) T.toEquiv t x L)
    (j : Fin d) (ht : t < lam j) (hgap : ∀ i, t < lam i → i = j)
    (h1 : finrank ℝ (V x j) = 1) : L.dim = 1 := by
  let P : E(L.dim) →ₗ[ℝ] TangentSpace I(d) x :=
    (mfderiv 𝓘(ℝ, E(L.dim)) I(d) L.param 0).toLinearMap
  have hp : Function.Injective P := L.immersion 0
  have he : LinearMap.range P = V x j := by
    apply ((H.rates x hx).disk_eq_band q hf hi H.decreasing.injective h).trans
    exact le_antisymm (iSup₂_le fun i hi' => (congrArg (V x) (hgap i hi')).le)
      (le_iSup₂_of_le j ht le_rfl)
  rw [← h1, ← he, LinearMap.finrank_range_of_inj hp, finrank_euclideanSpace_fin]

variable [IsContMDiffRiemannianBundle I(d) ∞ E(d) TX(d,M)] [ConnectedSpace M]
    [IsRiemannianManifold I(d) M] [IsProbabilityMeasure μ]
    {τ : ℝ} {arc : M → ℝ → M} {f : C1PlusHolderDiffeo I(d) M α} {u : M → ℝ}

namespace StrongArc.ArcMap

theorem ae_covers_at (C : ArcMap f.toHomeomorph.toEquiv arc τ u)
    (q : ∀ y : M, W ≃ₗᵢ[ℝ] TangentSpace I(d) y)
    (he : Ergodic f μ) (hu : ∀ y, 1 ≤ u y)
    (hl : ∀ y, MDifferentiableAt 𝓘(ℝ, ℝ) I(d) (arc y) 0 ∧ ‖velocity d (arc y) 0‖ = 1)
    (hB : 2 ≤ C.B) (hr : RatesRealized d μ f lam) (hdec : StrictAnti lam)
    (j : Fin d) (ht : 0 < t) (hta : t < lam j) (hgap : ∀ i, t ≤ lam i → i = j)
    (hpast : ∀ᵐ x ∂μ, HasRate (fun n => pastProduct f.toHomeomorph.toEquiv u n x) (lam j)) :
    ∀ᵐ x ∂μ, C.CoversAt t x := by
  let : IsContinuousRiemannianBundle E(d) TX(d,M) := by
    obtain ⟨g, hg, hg'⟩ := (inferInstance :
      IsContMDiffRiemannianBundle I(d) ∞ E(d) TX(d,M)).exists_contMDiff
    exact ⟨g,hg.continuous,hg'⟩
  obtain ⟨A, V, H⟩ := hr.simple_spectrum (T := f.toHomeomorph.toMeasurableEquiv)
    hdec he f.holder.1 f.holder_symm.1
  have hg : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(d) f x ∩ Ici t) (lam j) := by
    filter_upwards [H.full] with x hx
    change IsLeast (exponentsAt I(d) f.toHomeomorph.toMeasurableEquiv x ∩ Ici t) _
    rw [H.exponentsAt_eq hx]
    refine ⟨⟨mem_range_self _, hta.le⟩, ?_⟩
    rintro _ ⟨⟨i,rfl⟩,hi⟩
    exact (congrArg lam (hgap i hi)).ge
  filter_upwards [H.full, ae_leafBall_topology f μ he ht hta hg, hpast] with x hx hL ha
  obtain ⟨D,hD,htop,_,_,hw⟩ := hL
  have hd := H.disk_dim_one q f.holder.1 f.holder_symm.1 hx hD j hta
    (fun i hi => hgap i hi.le) (H.rank_one x hx j)
  have hdim : finrank ℝ E(D.dim) = finrank ℝ ℝ := by
    rw [finrank_euclideanSpace_fin, Module.finrank_self, hd]
  refine C.covers_of_tube hu ht hta ha ?_ (P := D.param) hD.center D.injective htop
    ?_ (ContinuousLinearEquiv.ofFinrankEq hdim)
  · have hl' := radial_of_velocity (hl x).1 (hl x).2
    rw [C.origin] at hl'
    exact hl'.mono fun _ hs => hs.trans (mul_le_mul_of_nonneg_right hB dist_nonneg)
  · intro W hW
    rw [← show D.param 0 = x from hD.center]
    exact (hw 0 W).mp hW

end StrongArc.ArcMap

end LedrappierYoung
