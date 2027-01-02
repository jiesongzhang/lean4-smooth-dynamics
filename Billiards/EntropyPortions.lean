module

public import Billiards.EntropyCircular
public import Billiards.EntropyTangent
public import Billiards.EntropyBeams

/-! # The four boundary portions and their supporting normals -/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Optics Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ} {f : Frame E}

structure Installed (S : SideCurves f δ) (O : Oval E) : Prop where
  plane : Full f
  positive : 0 < S.radius
  circular : O.Circular f.vertical S.radius
  left : ∀ y ∈ Set.Ioo (-δ) δ, S.L y ∈ frontier O.body ∧ ⟪S.L y,f.V⟫_ℝ = y
  right : ∀ y ∈ Set.Ioo (-δ) δ, S.R y ∈ frontier O.body ∧ ⟪S.R y,f.V⟫_ℝ = y

def Served (S : SideCurves f δ) (d : ℕ) (y z : ℝ) : Prop :=
  ∃ s t : ℝ, HasDerivAt S.L (f.tangent s) y ∧ HasDerivAt S.R (f.tangent t) z ∧
    f.Reflects S.radius d (S.L y) (S.R z) s t

namespace Installed

variable {S : SideCurves f δ} {O : Oval E} (H : Installed S O)
  {y z : ℝ} {d : ℕ} {u : E}
include H

theorem cross (hy : y ∈ Set.Ioo (-δ) δ) :
    S.L y ≠ S.R y ∧ dir (S.L y - S.R y) = -f.H :=
  H.plane.horizontal (S.nearL y hy) (S.nearR y hy) ((H.left y hy).2.trans (H.right y hy).2.symm)

theorem left_normal (hy : y ∈ Set.Ioo (-δ) δ)
    (ht : HasDerivAt S.L (f.tangent (f.slope u)) y) (hu : 0 ≤ ⟪u,f.H⟫_ℝ) :
    O.normal (S.L y) = dir (-f.H - u) := by
  have hp := (H.left y hy).1
  have inside : ∀ᶠ t in 𝓝 y, S.L t ∈ O.body :=
    (isOpen_Ioo.eventually_mem hy).mono (fun t ht => O.boundary_inside (H.left t ht).1)
  obtain ⟨hne, hd⟩ := H.cross hy
  have side := O.transverse hp (H.right y hy).1 hne.symm
  rw [dir_flip (S.R y), hd, neg_neg, real_inner_comm] at side
  exact H.plane.bisector_left (O.unit _ hp) side (O.orthogonal hp inside ht) hu

theorem right_normal (hy : y ∈ Set.Ioo (-δ) δ)
    (ht : HasDerivAt S.R (f.tangent (f.slope u)) y) (hu : 0 ≤ ⟪u,f.H⟫_ℝ) :
    O.normal (S.R y) = dir (u + f.H) := by
  have hp := (H.right y hy).1
  have inside : ∀ᶠ t in 𝓝 y, S.R t ∈ O.body :=
    (isOpen_Ioo.eventually_mem hy).mono (fun t ht => O.boundary_inside (H.right t ht).1)
  obtain ⟨hne, hd⟩ := H.cross hy
  have side := O.transverse hp (H.left y hy).1 hne
  rw [hd, inner_neg_left, real_inner_comm] at side
  exact H.plane.bisector_right (O.unit _ hp) (by linarith) (O.orthogonal hp inside ht) hu

variable [CompleteSpace E]

theorem beam_normals (p : Frame.Ports f) (hd : d%2 = 1)
    (hy : y ∈ Set.Ioo (-δ) δ) (hz : z ∈ Set.Ioo (-δ) δ)
    (ha : p.A.pt = S.L y) (hb : p.B.pt = S.R z) (beam : Served S d y z) :
    O.normal p.A.pt = dir (-f.H - p.u S.small d) ∧
    O.normal p.B.pt = dir (p.w S.small d + f.H) := by
  obtain ⟨s, t, hL, hR, hits⟩ := beam
  rw [← ha, ← hb] at hits
  obtain ⟨hs, ht⟩ := reflected_slopes p hd S.small hits
  rw [hs] at hL
  rw [ht] at hR
  rw [ha, hb]
  exact ⟨H.left_normal hy hL (p.u_forward S.small d),
    H.right_normal hz hR (p.w_forward S.small d)⟩

theorem cap_normal (p : Frame.Ports f) (hd : d%2 = 1) (i : ℤ) :
    let n := p.chain S.small d
    f.vertical.impact S.radius n i ∈ frontier O.body ∧
    O.normal (f.vertical.impact S.radius n i) = n i := by
  have hu := (p.solved S.small d).unit S.small i
  have hit := cap_margin hd S.small (p.solved S.small d) i
  exact ⟨H.circular i _ hu hit, H.circular.radial H.positive i hu hit⟩

end Installed
end Billiards.Entropy
