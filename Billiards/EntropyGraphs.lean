module

public import Billiards.EntropyPortions

/-! # Reading the scalar side graphs as boundary curves -/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Optics Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : Frame E}
  {δ ρ y z s t : ℝ} {S : SideCurves f δ} {d : ℕ} {L R : ℝ → ℝ}

theorem graph_deriv (f : Frame E) (h : HasDerivAt L s y) :
    HasDerivAt (fun x => f.coord (L x) x) (f.tangent s) y := by
  have hd := (h.smul_const f.H).add ((hasDerivAt_id' y).smul_const f.V)
  rw [one_smul] at hd
  exact hd

theorem graph_smooth (f : Frame E) (h : ContDiffOn ℝ 1 L (Set.Icc (-δ) δ)) :
    ContDiffOn ℝ 1 (fun x => f.coord (L x) x) (Set.Icc (-δ) δ) :=
  (h.smul contDiffOn_const).add (contDiffOn_id.smul contDiffOn_const)

theorem coord_near (f : Frame E) (a x y : ℝ) :
    ‖f.coord x y - a • f.H‖ ≤ |x-a| + |y| := by
  rw [Frame.coord, add_sub_right_comm, ← sub_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, f.h_unit, f.v_unit, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs]

/-- Turn scalar side graphs with the stated strip bounds into curves. -/
def SideCurves.ofGraphs (f : Frame E) (hδ : 0 < δ) (hr : |ρ| ≤ 1/1024)
    (hL : ContDiffOn ℝ 1 L (Set.Icc (-δ) δ)) (hR : ContDiffOn ℝ 1 R (Set.Icc (-δ) δ))
    (left : ∀ y ∈ Set.Ioo (-δ) δ, |L y + 1| + |y| ≤ 1/64)
    (right : ∀ y ∈ Set.Ioo (-δ) δ, |R y - 1| + |y| ≤ 1/64) :
    SideCurves f δ where
  radius := ρ
  small := hr
  positive := hδ
  L y := f.coord (L y) y
  R y := f.coord (R y) y
  left := graph_smooth f hL
  right := graph_smooth f hR
  nearL y hy := by
    have h := coord_near f (-1) (L y) y
    rw [neg_one_smul, sub_neg_eq_add (L y) 1] at h
    exact h.trans (left y hy)
  nearR y hy := by
    have h := coord_near f 1 (R y) y
    rw [one_smul] at h
    exact h.trans (right y hy)

theorem Installed.of_graphs {O : Oval E} (plane : Full f) (hr : 0 < S.radius)
    (arcs : O.Circular f.vertical S.radius)
    (hL : ∀ y ∈ Set.Ioo (-δ) δ, S.L y = f.coord (L y) y)
    (hR : ∀ y ∈ Set.Ioo (-δ) δ, S.R y = f.coord (R y) y)
    (left : ∀ y ∈ Set.Ioo (-δ) δ, f.coord (L y) y ∈ frontier O.body)
    (right : ∀ y ∈ Set.Ioo (-δ) δ, f.coord (R y) y ∈ frontier O.body) :
    Installed S O := by
  refine ⟨plane, hr, arcs, ?_, ?_⟩
  · intro y hy
    rw [hL y hy]
    exact ⟨left y hy, f.coord_v _ _⟩
  · intro y hy
    rw [hR y hy]
    exact ⟨right y hy, f.coord_v _ _⟩

/-- The global curves need only agree locally with the paired solutions.
This accommodates the cutoffs at the endpoints of beam intervals. -/
theorem Served.of_graph
    (left : S.L =ᶠ[𝓝 y] fun a => f.coord (L a) a)
    (right : S.R =ᶠ[𝓝 z] fun a => f.coord (R a) a)
    (hL : HasDerivAt L s y) (hR : HasDerivAt R t z)
    (path : f.Reflects S.radius d (f.coord (L y) y) (f.coord (R z) z) s t) :
    Served S d y z := by
  refine ⟨s, t, (graph_deriv f hL).congr_of_eventuallyEq left,
    (graph_deriv f hR).congr_of_eventuallyEq right, ?_⟩
  rw [left.eq_of_nhds, right.eq_of_nhds]
  exact path

theorem Served.of_beam {v : Billiards.Optics.Window} {a : ℝ} (beam : f.Beam S.radius d v L R)
    (ha : a ∈ Set.Ioo (-2:ℝ) 2)
    (hy : y = v.a.1 + v.b.1 * a) (hz : z = v.a.2 + v.b.2 * a)
    (left : S.L =ᶠ[𝓝 y] fun u => f.coord (L u) u)
    (right : S.R =ᶠ[𝓝 z] fun u => f.coord (R u) u) : Served S d y z := by
  subst y
  subst z
  obtain ⟨p, q, hp, hq, path⟩ := beam.2.2 a ha
  exact Served.of_graph left right hp hq path

end Billiards.Entropy
