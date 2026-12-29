import TheoremBBridge.GeneralLiftCut
import TheoremBBridge.SpectrumVolumeChart
import PesinBridge.TheoremAPartitions

/-!
# Realization of the intrinsic entropy of a fast leaf

A gap at the cut makes every backward tube a subset of the
corresponding fast leaf almost everywhere. This turns the relative
tube criterion into ordinary subordination modulo measure zero.
-/

open MeasureTheory Filter Set Manifold Bundle InvariantGraphs
open SmoothDynamics.Frame SmoothDynamics.Pesin RenormalisationCLT.Pesin
open InvariantGraphs.LedrappierYoung
open scoped ContDiff Manifold

namespace InvariantGraphs

theorem RelativeFastLabel.subordinate {X Y : Type} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {f : X ≃ X} {t : ℝ} {b : X → Y}
    (H : RelativeFastLabel μ f t b) (ht : ∀ᵐ x ∂μ, ∀ r : ℝ, Tube f t r x ⊆ FastLeaf f t x) :
    SubordinateMod μ f t b := by
  obtain ⟨S, hS, hs⟩ := H
  obtain ⟨C, hC, hm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hS)
  have hsub : Cᶜ ⊆ S := fun x hx => Classical.byContradiction fun h => hx (hC h)
  refine ⟨Cᶜ, hm.compl, ae_iff.mpr (by simpa using hn), ?_⟩
  filter_upwards [hs, ht] with x hx h
  obtain ⟨h₁, r, hr, h₂⟩ := hx
  refine ⟨fun y hy he => ?_, r, hr, ?_⟩
  · rw [fastLeaf_eq]
    exact h₁ y (hsub hy) he
  · intro y hy
    exact h₂ y (hsub hy.2) (by rw [← fastLeaf_eq]; exact h r hy.1) hy.1

end InvariantGraphs

namespace LedrappierYoung

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d : ℕ} {N : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [IsManifold I(d) ∞ N]
  [RiemannianBundle R(d,N)]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [ConnectedSpace N]
  [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
  {β a t : ℝ} {ν : Measure N} [IsProbabilityMeasure ν]

set_option maxHeartbeats 1300000 in
/-- A fast cutoff always admits an increasing subordinate partition,
and its one-step entropy is the tangent flag entropy at the next exponent. -/
theorem intrinsic_cut_of_gap (F : C1PlusHolderDiffeo I(d) N β) (he : Ergodic F ν)
    (ht : 0 < t) (hta : t < a)
    (hg : ∀ᵐ z ∂ν, IsLeast (exponentsAt I(d) F z ∩ Ici t) a) :
    let S := F.toHomeomorph.toMeasurableEquiv
    ∃ (g : ℝ) (P : MeasurablePartition N), CutEntropy ν S t a g ∧
      IncreasingSubordinate ν S.toEquiv t P.index ∧ HasFastEntropy ν S.toEquiv t g := by
  let S := F.toHomeomorph.toMeasurableEquiv
  have hs : Ergodic S ν := he
  obtain ⟨σ, hσ, hgap⟩ := exists_gap_below_cut F ν he ht hta hg
  obtain ⟨_, _, hD⟩ := fastLeaf_gap_control F ν he ht hσ hta hgap
  have hd : ∀ᵐ z ∂ν, ∃ L : ImmersedLeaf I(d) N β, FastDisk I(d) S.toEquiv t z L := by
    filter_upwards [hD] with z hz
    obtain ⟨L, _, hL⟩ := hz
    exact ⟨L, hL⟩
  obtain ⟨P, hinc, hin, hout, hblock⟩ := exists_fast_partition (f := S.toEquiv)
    he F.toHomeomorph.continuous F.toHomeomorph.symm.continuous ht hd
  have H : FastAtoms ν S.toEquiv t P := ⟨hinc, hin, hout, hblock⟩
  have hsub := H.subordinate (ae_tube_subset_fastLeaf F ν he ht hta hg)
  obtain ⟨G, hG, hG'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨G, hG.continuous, hG'⟩
  have hu := chartHolder_of_pesin F.holder F.β_pos F.β_le_one
  obtain ⟨k, lam, _, _, _, L, _, R, A⟩ :=
    ledrappier_young_general hs F.holder.1 F.holder_symm.1 hu
  obtain ⟨z, hz, hx⟩ := (R.full.and hg).exists
  change IsLeast (exponentsAt I(d) S z ∩ Ici t) a at hx
  rw [R.exponentsAt_eq hz] at hx
  obtain ⟨i, hi⟩ := hx.1.1
  have hi₀ : 0 < lam i := hi.symm ▸ ht.trans hta
  have hcut : CutEntropy ν S t a (flagEntropy ν S.toEquiv L (i.val+1)) := by
    refine FastEntropy.cut ?_ (R.leafSpectrum hs F.holder.1 F.holder_symm.1 hu)
      hs.toMeasurePreserving F.toHomeomorph.symm.continuous ht hx hta
    exact ⟨L (i.val+1), hi ▸ (A.intrinsic i hi₀).1,
      A.observations _ (Nat.succ_pos _) ((A.positive i).mp hi₀)⟩
  exact ⟨_, P, hcut, hsub, hcut.intrinsic hs.toMeasurePreserving
    F.toHomeomorph.symm.continuous ht hsub⟩

end LedrappierYoung
