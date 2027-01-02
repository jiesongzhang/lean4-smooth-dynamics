module

public import Billiards.OpticsJets
public import Billiards.OpticsVariation
public import Billiards.OpticsSupply

@[expose] public section

/-!
# Uniform positive curvature of the reference arcs

The two reference graphs have signed curvature in the required directions
on a two-sided interval. The width of this interval is fixed before the
cap radius is chosen and works for every sufficiently small radius.
-/

noncomputable section

open scoped ContDiff

namespace Billiards.Optics

theorem focus_bound : (12:ℝ)/5 < focus := by
  nlinarith [focus_sq,focus_gt]

theorem parabola_slope {x : ℝ} (hx : |x| ≤ (1:ℝ)/4096) :
    |deriv leftGraph x| < 9/20 ∧ |deriv rightGraph x| < 9/20 := by
  rw [(left_derivative x).deriv,(right_derivative x).deriv]
  have hs : |x-1| ≤ |x|+1 := by simpa [sub_eq_add_neg] using abs_add_le x (-1)
  have ht : |-x-1| ≤ |x|+1 := by simpa [sub_eq_add_neg] using abs_add_le (-x) (-1)
  constructor <;> rw [abs_div, abs_of_pos focus_pos, div_lt_iff₀ focus_pos] <;>
    linarith [focus_bound]

theorem parabola_curvature (x : ℝ) :
    1/3 < deriv (deriv leftGraph) x ∧ deriv (deriv rightGraph) x < -1/3 := by
  rw [(left_curvature x).deriv,(right_curvature x).deriv]
  constructor
  · rw [lt_div_iff₀ focus_pos]
    linarith [focus_lt]
  · rw [div_lt_iff₀ focus_pos]
    linarith [focus_lt]

namespace CRow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Frame E} {ρ : ℝ} {hr : |ρ| ≤ (1:ℝ)/1024} {A B : ℝ → ℝ}
    {ε L δ : ℝ}

theorem Scope.width_bound (H : Scope ε L) :
    2*constant ε L*(size ε L+size ε L) ≤ (1:ℝ)/2 := by
  have hp : 0 < constant ε L := by linarith [H.one_le]
  have hu : size ε L ≤ ε/(64*constant ε L) := min_le_right _ _
  rw [le_div_iff₀ (by positivity : 0 < 64*constant ε L)] at hu
  linarith [H.small]

theorem Planar.arcs (h : Planar f) (H : Scope ε L)
    (ha : f.Reference hr A B) (hs : |ρ| < ε)
    (hk : constant ε L * |ρ| ≤ size ε L / 4096)
    (hδ : δ ≤ size ε L / 8) : ReferenceArcs A B δ := by
  let w := size ε L
  have hw : 0 < w := H.size_pos
  have hw' : w ≤ (1:ℝ)/4096 := min_le_left _ _
  have hu (x : ℝ) (hx : |x| ≤ 2*δ) : |x| ≤ w/4 := by unfold w; linarith
  obtain ⟨F,G,hd,he⟩ := h.reference_disks H ha hs hw (le_refl _)
  have hb (z : ℂ) (hz : ‖z‖ < 2) := hd.bound (by linarith [H.one_le]) hw hw
    (by positivity) H.width_bound hz
  have hleft (x : ℝ) (hx : |x| ≤ 2*δ) :=
    first_two_bounds hw (by linarith) (hu x hx) (P := F) (g := A) (b := leftGraph)
      (fun _ ht => (he _ ht).1) hd.left_hol (fun _ hz => (hb _ hz).1) hk
      (by unfold leftGraph; fun_prop)
  have hright (x : ℝ) (hx : |x| ≤ 2*δ) :=
    first_two_bounds hw (by linarith) (hu x hx) (P := G) (g := B) (b := rightGraph)
      (fun _ ht => (he _ ht).2) hd.right_hol (fun _ hz => (hb _ hz).2) hk
      (by unfold rightGraph leftGraph; fun_prop)
  refine ⟨ha.left_zero,ha.right_zero,fun x hx => (hleft x hx).1,
    fun x hx => (hright x hx).1,?_,?_,?_,?_⟩
  · intro x hx
    have hp := parabola_slope (show |x| ≤ (1:ℝ)/4096 by linarith [hu x hx])
    linarith [(hleft x hx).2.1, abs_sub_abs_le_abs_sub (deriv A x) (deriv leftGraph x)]
  · intro x hx
    have hp := parabola_slope (show |x| ≤ (1:ℝ)/4096 by linarith [hu x hx])
    linarith [(hright x hx).2.1, abs_sub_abs_le_abs_sub (deriv B x) (deriv rightGraph x)]
  · intro x hx
    linarith [abs_le.mp (hleft x hx).2.2,parabola_curvature x]
  · intro x hx
    linarith [abs_le.mp (hright x hx).2.2,parabola_curvature x]

end CRow
end Billiards.Optics
