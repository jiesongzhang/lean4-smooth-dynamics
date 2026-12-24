import PesinBridge.JacobianEntropy
import PesinBridge.TubeReference

/-!
# Restricting a geometric change of variables to the constructed atoms

The area identity is on whole fast leaves. The regularity estimate
is required only for Hausdorff-almost every point in each bounded tube.
Neither assumption depends on a partition or a disintegration.
-/

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped ENNReal MeasureTheory NNReal
open RenormalisationCLT.Pesin RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalCylinder
open SmoothDynamics.ConditionalTransport

namespace InvariantGraphs

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X ≃ X} {t : ℝ} {P : MeasurablePartition X}
    {K : Kernel (ℕ → Bool) X} {ψ : X → ℝ}

/-- Geometric inputs for the leafwise log Jacobian ψ. -/
structure VolumeJacobian (μ : Measure X) (f : X ≃ X) (t : ℝ) (du : ℕ) (ψ : X → ℝ) : Prop where
  meas : Measurable ψ
  integrable : Integrable ψ μ
  area : ∀ᵐ x ∂μ,
    (((μH[(du : ℝ)] : Measure X).restrict (FastLeaf f t x)).withDensity
      (fun y => ENNReal.ofReal (Real.exp (ψ y)))).map f =
      (μH[(du : ℝ)] : Measure X).restrict (FastLeaf f t (f x))
  distortion : ∀ᵐ x ∂μ, ∀ R : ℝ, 0 < R → ∃ β C ε : ℝ, 0 < β ∧ 0 ≤ C ∧ ε < β * t ∧
    ∀ᵐ y ∂(μH[(du : ℝ)] : Measure X).restrict (Tube f t R x), PastHolder f ψ β C ε x y

variable {du : ℕ}

omit [IsProbabilityMeasure μ] in
/-- A globally Hölder log Jacobian satisfies the tube condition with
no growth of the Hölder constant along the backward orbit. -/
theorem volumeJacobian_of_holder [IsFiniteMeasure μ] {β C : ℝ≥0} (ht : 0 < t)
    (hβ : 0 < β) (hψ : HolderWith C β ψ)
    (ha : ∀ᵐ x ∂μ, (((μH[(du : ℝ)] : Measure X).restrict (FastLeaf f t x)).withDensity
      (fun y => ENNReal.ofReal (Real.exp (ψ y)))).map f =
      (μH[(du : ℝ)] : Measure X).restrict (FastLeaf f t (f x))) :
    VolumeJacobian μ f t du ψ := by
  refine ⟨(hψ.continuous hβ).measurable, (hψ.continuous hβ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace ψ), ha, ?_⟩
  have hb : (0 : ℝ) < β := hβ
  exact .of_forall fun _ _ _ =>
    ⟨β, C, 0, hb, C.coe_nonneg, mul_pos hb ht, .of_forall fun _ => pastHolder_of_holderWith hψ⟩

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
/-- The subatom at time one is exactly the preimage of the next atom.
Monotonicity puts this preimage inside the current leaf. -/
theorem FastAtoms.restrict_area (p : FastAtoms μ f t P)
    (hf : MeasurePreserving f μ μ) (hleaf : ∀ᵐ x ∂μ, ∀ R : ℝ, Tube f t R x ⊆ FastLeaf f t x)
    {ρ : Measure X} {J : X → ℝ≥0∞}
    (harea : ∀ᵐ x ∂μ, ((ρ.restrict (FastLeaf f t x)).withDensity J).map f =
      ρ.restrict (FastLeaf f t (f x))) :
    ∀ᵐ x ∂μ, (((ρ.restrict (P.atom x)).restrict (atom f P.index x 1)).withDensity J).map f =
      ρ.restrict (P.atom (f x)) := by
  have hl := p.leaf hleaf
  filter_upwards [harea, hl, hf.quasiMeasurePreserving.ae hl] with x hx h1 h2
  have hm : MeasurableSet (P.atom (f x)) := P.measurable_index (measurableSet_singleton _)
  have he : f ⁻¹' P.atom (f x) = atom f P.index x 1 := rfl
  have hsub : atom f P.index x 1 ⊆ P.atom x := antitone p.increasing x (Nat.zero_le 1)
  have hsub' : P.atom (f x) ⊆ FastLeaf f t (f x) := fun y hy => h2 y hy
  have hsub'' : atom f P.index x 1 ⊆ FastLeaf f t x := fun y hy => h1 y (hsub hy)
  have h := congrArg (fun m : Measure X => m.restrict (P.atom (f x))) hx
  rw [Measure.restrict_map hf.measurable hm, restrict_withDensity (hf.measurable hm),
    Measure.restrict_restrict (hf.measurable hm), he, inter_eq_left.mpr hsub'',
    Measure.restrict_restrict hm, inter_eq_left.mpr hsub'] at h
  rwa [Measure.restrict_restrict (measurableSet_atom hf.measurable P.measurable_index x 1),
    inter_eq_left.mpr hsub]

/-- Supply the kernel-level conditions from the leafwise area identity
and one direction of absolute continuity for the given disintegration. -/
theorem VolumeJacobian.on_atoms (j : VolumeJacobian μ f t du ψ)
    (p : FastAtoms μ f t P) (hf : MeasurePreserving f μ μ)
    (hleaf : ∀ᵐ x ∂μ, ∀ R : ℝ, Tube f t R x ⊆ FastLeaf f t x)
    (hk : ∀ᵐ x ∂μ, K (P.index x) = (μH[(du : ℝ)] : Measure X).restrict (P.atom x))
    (hfin : ∀ᵐ x ∂μ, K (P.index x) univ ≠ ∞)
    (hcar : ∀ᵐ x ∂μ, ∀ᵐ y ∂K (P.index x), P.index y = P.index x)
    (hs : ∀ᵐ x ∂μ, TubeSupport f t x (K (P.index x)))
    (hac : ∀ᵐ x ∂μ, law μ P.index x ≪ (μH[(du : ℝ)] : Measure X)) :
    LeafJacobian μ f t P K ψ := by
  refine ⟨j.meas, hfin, hcar, hs, ?_, ?_, ?_⟩
  · filter_upwards [hk, hac, ae_same_label (μ := μ) P.measurable_index] with x hx h hmem
    rw [hx]
    have h' := h.restrict (P.atom x)
    rwa [Measure.restrict_eq_self_of_ae_mem hmem] at h'
  · filter_upwards [hk, hf.quasiMeasurePreserving.ae hk, p.restrict_area hf hleaf j.area]
      with x hx hy h
    rwa [hx, hy]
  · filter_upwards [hk, j.distortion, p.outer] with x hx h houter
    obtain ⟨R, hR⟩ := houter
    have hr : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    obtain ⟨β, C, ε, hβ, hC, hgap, hψ⟩ := h _ hr
    refine ⟨β, C, ε, hβ, hC, hgap, ?_⟩
    rw [hx]
    exact ae_mono (Measure.restrict_mono_set _ (hR.trans (tube_mono (le_max_left R 1)))) hψ

end InvariantGraphs
