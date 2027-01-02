module

public import Billiards.EntropyOval

/-!
# Continuity on the compact family of long chords

Parameterize a phase by a pair of boundary points at least 1/2 apart.
Instead of solving for the flight length by an implicit function argument,
we descend continuity along a map from a compact space to a Hausdorff space.
This also gives a compact set of phases avoiding all tangent directions.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Optics
open scoped InnerProductSpace

theorem continuousOn_compact_image {X Y Z : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    {s : Set X} {f : X → Y} {g : Y → Z} (hs : IsCompact s) (hf : ContinuousOn f s)
    (hg : ContinuousOn (g ∘ f) s) : ContinuousOn g (f '' s) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  let A := s ∩ (g ∘ f) ⁻¹' t
  have ca : IsCompact A := hs.of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed hs.isClosed ht) Set.inter_subset_left
  refine ⟨f '' A, (ca.image_of_continuousOn (hf.mono Set.inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨⟨x, ⟨hx, hy⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨hx.2, hy⟩

namespace Oval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (O : Oval E)

def chords : Set (E × E) :=
  {z ∈ frontier O.body ×ˢ frontier O.body | (1:ℝ)/2 ≤ dist z.1 z.2}

theorem compact_chords : IsCompact O.chords := by
  have h := O.boundary_compact.prod O.boundary_compact
  exact h.of_isClosed_subset
    (h.isClosed.isClosed_le continuousOn_const (continuous_fst.dist continuous_snd).continuousOn)
    (fun _ hz => hz.1)

theorem chord_ne {z : E × E} (hz : z ∈ O.chords) : z.2 ≠ z.1 := by
  intro h
  have low := hz.2
  rw [h, dist_self] at low
  norm_num at low

def depart (z : E × E) : E × E := (z.1, dir (z.2 - z.1))

def phases : Set (E × E) := depart '' O.chords

theorem direction_cont :
    ContinuousOn (fun z : E × E => dir (z.2-z.1)) O.chords := by
  have h : ContinuousOn (fun z : E × E => z.2-z.1) O.chords :=
    (continuous_snd.sub continuous_fst).continuousOn
  exact (h.norm.inv₀ (fun _ hz => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (O.chord_ne hz)))).smul h

theorem depart_cont : ContinuousOn depart O.chords :=
  continuous_fst.continuousOn.prodMk O.direction_cont

theorem compact_phases : IsCompact O.phases :=
  O.compact_chords.image_of_continuousOn O.depart_cont

theorem phase_transverse {z : E × E} (hz : z ∈ O.phases) :
    ⟪z.2, O.normal z.1⟫_ℝ < 0 := by
  obtain ⟨w, hw, rfl⟩ := hz
  exact O.transverse hw.1.1 hw.1.2 (O.chord_ne hw)

/-- Uniform distance from tangency, including all limit points. -/
theorem uniform_transverse (hne : O.phases.Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ O.phases, ⟪z.2, O.normal z.1⟫_ℝ ≤ -c := by
  have hn : ContinuousOn (fun z : E × E => O.normal z.1) O.phases := by
    apply O.continuous.comp continuous_fst.continuousOn
    rintro _ ⟨w, hw, rfl⟩
    exact hw.1.1
  have hc : ContinuousOn (fun z : E × E => ⟪z.2, O.normal z.1⟫_ℝ) O.phases :=
    continuous_snd.continuousOn.inner hn
  obtain ⟨z, hz, extremum⟩ := O.compact_phases.exists_isMaxOn hne hc
  refine ⟨-⟪z.2, O.normal z.1⟫_ℝ, neg_pos.mpr (O.phase_transverse hz), ?_⟩
  intro w hw
  rw [neg_neg]
  exact extremum hw

theorem collision_cont : ContinuousOn O.collision O.phases := by
  apply continuousOn_compact_image O.compact_chords O.depart_cont
  have hn : ContinuousOn (fun z : E × E => O.normal z.2) O.chords :=
    O.continuous.comp continuous_snd.continuousOn (fun _ hz => hz.1.2)
  have hd := O.direction_cont
  have hc : ContinuousOn (fun z : E × E =>
      (z.2, bounce (dir (z.2-z.1)) (O.normal z.2))) O.chords :=
    continuous_snd.continuousOn.prodMk (hd.sub
      ((continuousOn_const.mul (hd.inner (𝕜 := ℝ) hn)).smul hn))
  apply hc.congr
  intro z hz
  exact O.collision_chord hz.1.1 hz.1.2 (O.chord_ne hz)

end Oval
end Billiards.Entropy
