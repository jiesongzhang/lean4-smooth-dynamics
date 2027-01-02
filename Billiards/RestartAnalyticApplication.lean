module

public import Billiards.RestartAnalytic
public import Billiards.RestartAnalyticBeams

/-! # Application to the actual smooth installation -/

@[expose] public section

noncomputable section
namespace Billiards.Flow.Family

open Billiards.AnalyticObstruction Billiards.Entropy Billiards.Optics Billiards.Coding Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {O : Oval E} {δ : ℝ} {f : Frame E} {I : Type} {W : Matching I}
  (F : Family O f δ W)

include F in
theorem not_analytic (full : Full f) (i : I) : ¬ AnalyticBoundary O := by
  intro h
  have hx : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hδ : 0 < δ := by
    obtain ⟨a,b⟩ := F.src i 0 hx
    linarith
  let L := windowSegment full hδ F.sectionInside
  have unit : ∀ v ∈ ({-f.H} : Set E), ‖v‖ = 1 := by
    intro v hv
    rw [Set.mem_singleton_iff.mp hv]
    rw [norm_neg, f.h_unit]
  have trans : ∀ v ∈ ({-f.H} : Set E), L.S.transverse v := by
    intro v hv
    rw [Set.mem_singleton_iff.mp hv]
    exact normal_launch f δ
  have isolated := isolated_return L h.regular (Set.finite_singleton (-f.H)) unit trans
    (F.window_return i 0 hx)
  let g := fun t => aim f ((W.src i).point t)
  have hc : Continuous g := by unfold g aim Frame.coord Beam.point; fun_prop
  have he := (hc.continuousAt (x := 0)).eventually isolated
  have he' := he.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one) : ∀ᶠ t in 𝓝 (0:ℝ), t < 1).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, ⟨ht, hu⟩, hv⟩ := ((he'.and hs).and eventually_mem_nhdsWithin).exists
  have ht' : 0 < t := hv
  have eq := ht (F.window_return i t ⟨ht'.le,hu.le⟩)
  have height := congrArg (fun q : E × E => Y f q.1) eq
  simp only [g, aim, Y_coord] at height
  exact ht'.ne ((W.src i).point_injective height).symm

end Billiards.Flow.Family
