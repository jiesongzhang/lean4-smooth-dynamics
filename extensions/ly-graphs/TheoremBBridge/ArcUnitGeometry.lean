import TheoremBBridge.ArcUnitCompare
import TheoremBBridge.SlopeConstruct

/-!
# Unoriented angles over unit-speed arcs

The comparison holds for any embedded family of strong arcs in the
designated line. A single full set of centers works for every choice
of signs of the unit representatives of the center line.
-/

open Set Filter MeasureTheory Manifold Bundle InvariantGraphs
open RenormalisationCLT.Pesin LedrappierYoung.Vertical
open scoped Topology ContDiff InnerProductSpace

namespace LedrappierYoung.StrongArc

variable {M W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Angular oscillation on the open interval of signed arclengths. -/
noncomputable def arcLengthOsc (arc : M → ℝ → M) (v : M → W) (x : M) (r : ℝ) : ℝ :=
  sSup ((fun s => Real.arccos |⟪v x,v (arc x s)⟫_ℝ|) '' Ioo (-r) r)

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "I" => 𝓘(ℝ,E)

variable [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [FiniteDimensional ℝ W] [ConnectedSpace M] [IsRiemannianManifold I M]
    {μ : Measure M} [IsProbabilityMeasure μ] {α t κ : ℝ}
    (Q : SmoothFrame 3 M W) {f : C1PlusHolderDiffeo I M α}
    {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I x)} {arc : M → ℝ → M}

set_option maxHeartbeats 1200000 in
theorem SmoothFrame.ae_arc_length (he : Ergodic f μ) (hf : ContMDiff I I 2 f)
    (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (hs : ∀ x, lineExpansion 3 f (L 0) x < lineExpansion 3 f (L 1) x)
    (hu : ∀ x, 1 < lineExpansion 3 f (L 2) x)
    (hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x)
    (D : StrongArcs 3 f arc (L 2))
    (ht : 0 < t) (hct : lineExponent 3 μ f (L 1) < t) (hta : t < lineExponent 3 μ f (L 2))
    (hκ : 0 < κ)
    (hang : ∀ᵐ x ∂μ, Tendsto (fun r => Real.log (arcAngleOsc f.toHomeomorph.toEquiv t
      (Q.observation (f := f) (hL 1)) x r) / Real.log r) (𝓝[>] 0) (𝓝 κ)) :
    ∀ᵐ x ∂μ, ∀ v : M → W, (∀ y, ‖v y‖ = 1 ∧ Q.q y (v y) ∈ L 1 y) →
      (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < arcLengthOsc arc v x r) ∧
        Tendsto (fun r => Real.log (arcLengthOsc arc v x r) / Real.log r) (𝓝[>] 0) (𝓝 κ) := by
  obtain ⟨_,⟨P⟩⟩ := Q.exists_lineFrame (f := f) hL hs (fun x => (hu x).le) hsep
  have h := D.unitSpeed (hL 2) (fun x => (hu x).le)
  obtain ⟨τ,hτ,hτ'⟩ := P.uniform hu
  obtain ⟨A,_,hA⟩ := P.exists_arcMap hf D.parameter h hτ hτ' hsep
  let lam := fun i : Fin 3 => lineExponent 3 μ f (L i.rev)
  have hslow : lineExponent 3 μ f (L 0) < lineExponent 3 μ f (L 1) := P.slow_lt
  have hdec : StrictAnti lam := by
    rw [Fin.strictAnti_iff_succ_lt]
    intro i
    fin_cases i
    · exact hct.trans hta
    · exact hslow
  have hg : ∀ i, t ≤ lam i → i = 0 := by
    intro i hi
    fin_cases i
    · rfl
    · exact (hct.not_ge hi).elim
    · exact ((hslow.trans hct).not_ge hi).elim
  have hd (y : M) := And.intro (h.smooth y 0 (by simpa using D.parameter.hr.le))
    (h.speed y 0 (by simpa using D.parameter.hr.le))
  have hfast := (P.motion hf).fast
  have hcov := A.ae_covers_at Q.q he hfast hd hA (P.realized he) hdec 0 ht hta hg
    (P.ae_past he 2)
  filter_upwards [hcov,P.ae_past he 2,hang] with x hx hx' hx'' v hv
  have hlim := A.interval_angle hfast ht hta hx' hx hκ hx''
  have heq (s : ℝ) :
      Real.arccos |⟪v x,v (arc x s)⟫_ℝ| =
      chordAngle (dist (Q.observation (f := f) (hL 1) x)
        (Q.observation (f := f) (hL 1) (arc x s))) :=
    (observed_eq_arccos (f := f) Q (hL 1) _ _ _ _
      (hv x).1 (hv (arc x s)).1 (hv x).2 (hv (arc x s)).2).symm
  simp only [arcLengthOsc,heq]
  exact hlim

end LedrappierYoung.StrongArc
