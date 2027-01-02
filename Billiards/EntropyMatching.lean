module

public import Billiards.EntropyMirrors
public import Billiards.EntropyGraphs

/-! # From a matched family to a collision set

The beam theorem only has to establish the real side equations for the
matched pairs of heights. The reflection counts are computed from the
two widths. Every orbit and normal identity used in the entropy argument
is recovered from these data and containment of the four arcs.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Coding Billiards.Optics Billiards.Restart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ} {f : Frame E} {ι : Type}

/-- The final cap index, starting at zero. -/
def depth (W : Matching ι) (M : ℕ) (i : ι) : ℕ :=
  reflections M (W.src i) (W.dst i) - 3

def ServedMatching (S : SideCurves f δ) (W : Matching ι) (D : ι → ℕ) : Prop :=
  ∀ i : ι, ∀ t ∈ Set.Icc (0:ℝ) 1,
    Served S (D i) ((W.src i).point t) ((W.dst i).point t)

namespace BeamChain

variable {Q A : Type} {blank : A} {T : Table Q A}
  (S : BeamChain T δ blank f) {O : Oval E}

/-- The only local optical input about a whole family of beams. -/
def Routing : Prop := ServedMatching S.sides S.beams (depth S.beams S.M)

theorem depth_eq (c : Config Q A) : S.d c = depth S.beams S.M (address c) := rfl

variable {S}

theorem Routing.point (routing : S.Routing) (c : Config Q A) :
    Served S.sides (S.d c) (S.heightAt c) (S.heightAt (T.step c)) := by
  obtain ⟨t, ht, hy, hz⟩ := matched_points S.P.alphabet S.P.label S.P.scale S.P.pos blank T c
  rw [heightAt, heightAt, hy, hz]
  exact routing (address c) t ht

variable [CompleteSpace E]

theorem Routing.mirrors (routing : S.Routing) (H : Installed S.sides O) : S.Mirrors O := by
  have normals (c : Config Q A) := H.beam_normals (S.port c) (S.length_formula c).2
    (S.P.fits_height c) (S.P.fits_height (T.step c)) rfl rfl (routing.point c)
  exact ⟨fun c => ⟨(H.left _ (S.P.fits_height c)).1, (normals c).1⟩,
    fun c => ⟨(H.right _ (S.P.fits_height (T.step c))).1, (normals c).2⟩,
    fun c i _ => H.cap_normal (S.port c) (S.length_formula c).2 i,
    fun c => (H.cross (S.P.fits_height (T.step c))).2⟩

/-- The collision phases on all encoded trajectories, before closure. -/
def visited (S : BeamChain T δ blank f) : Set (E × E) :=
  {z | ∃ c i, i < S.length c ∧ z = S.ray c i}

theorem coded_eq (H : Installed S.sides O) (routing : S.Routing) :
    (S.data (routing.mirrors H).traces).coded = S.visited := by
  ext z
  constructor
  · rintro ⟨c, i, hi, rfl⟩
    exact ⟨c, i, hi, S.follows c (routing.mirrors H).traces i hi⟩
  · rintro ⟨c, i, hi, rfl⟩
    exact ⟨c, i, hi, (S.follows c (routing.mirrors H).traces i hi).symm⟩

end BeamChain
end Billiards.Entropy
