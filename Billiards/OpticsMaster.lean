module

public import Billiards.OpticsCompare
public import Billiards.OpticsReference
public import Billiards.OpticsPhysical

@[expose] public section

/-!
# A common pair of real reference graphs

Solve the limiting ODE once, on a diagonal window. Independence of the two
limits permits resampling the left and right graphs at different heights.
All sufficiently small windows then use the values of these same graphs
as their initial data.
-/

noncomputable section

open Set

namespace Billiards.Optics

def smallHeight (y : ℝ) := |y| < (1:ℝ)/512

def diagonal : Window where
  a := (0,0)
  b := (1/1024,1/1024)
  x₀ := centers
  offsets := by norm_num [Prod.norm_def]
  widths := by norm_num [Prod.norm_def, Real.norm_eq_abs]
  initial := by simp

theorem height_param {y : ℝ} (h : smallHeight y) :
    1024*y ∈ Ioo (-2:ℝ) 2 := by
  obtain ⟨ha,hb⟩ := abs_lt.mp h
  constructor <;> linarith

theorem diag_height (y : ℝ) : diagonal.height (1024*y) = (y,y) := by
  ext <;> simp [Window.height, diagonal] <;> ring

theorem diag_graphs (α : ℝ → Pair) (y : ℝ) :
    diagonal.leftGraphOf α y = (α (1024*y)).1 ∧
    diagonal.rightGraphOf α y = (α (1024*y)).2 := by
  have h : (y-0) / (1/1024:ℝ) = 1024*y := by ring
  constructor
  · simp only [Window.leftGraphOf, physical, diagonal, h]
  · simp only [Window.rightGraphOf, physical, diagonal, h]

theorem reassemble_pair (x y : Pair) (r : ℝ) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖(x.1,y.2)‖ ≤ r := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le ((pair_fst x).trans hx) ((pair_snd y).trans hy)

theorem Window.Solution.offset {v : Window} {F : Pair → Pair → Pair} {α : ℝ → Pair}
    (h : v.Solution F α) (hf : Controlled F) (t : ℝ) (ht : t ∈ Ioo (-2:ℝ) 2) :
    ‖α t - v.x₀‖ ≤ (1:ℝ)/256 := by
  have hm := (convex_Ioo (-2:ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (h.ode u hu).hasDerivWithinAt) (fun u _ => v.rhs_bound hf u (α u))
    (show (0:ℝ) ∈ Ioo (-2:ℝ) 2 by constructor <;> norm_num) ht
  rw [h.initial, sub_zero, Real.norm_eq_abs] at hm
  linarith [show |t| ≤ 2 from abs_le.mpr (Ioo_subset_Icc_self ht)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ρ : ℝ}

namespace Frame

variable (f : Frame E) (hr : |ρ| ≤ (1:ℝ)/1024)

/-- Two reference graphs, with the equations true at all mixed pairs of
heights in a fixed interval. -/
structure Reference (L R : ℝ → ℝ) : Prop where
  left_zero : L 0 = -1
  right_zero : R 0 = 1
  away : ∀ y z, smallHeight y → smallHeight z →
    ‖(L y,R z) - centers‖ ≤ (1:ℝ)/256
  equations : ∀ y z, smallHeight y → smallHeight z →
    HasDerivAt L (f.refField hr (L y,R z) (y,z)).1 y ∧
    HasDerivAt R (f.refField hr (L y,R z) (y,z)).2 z

theorem exists_reference : ∃ L R : ℝ → ℝ, f.Reference hr L R := by
  obtain ⟨α,hα⟩ := f.reference_ode hr diagonal
  let L := diagonal.leftGraphOf α
  let R := diagonal.rightGraphOf α
  have hnear (y z : ℝ) (hy : smallHeight y) (hz : smallHeight z) :
      ‖(L y,R z) - centers‖ ≤ (1:ℝ)/256 := by
    have ha := hα.offset (f.ref_control hr) _ (height_param hy)
    have hb := hα.offset (f.ref_control hr) _ (height_param hz)
    unfold L R
    rw [(diag_graphs α y).1, (diag_graphs α z).2]
    exact reassemble_pair _ _ _ ha hb
  refine ⟨L, R, ?_, ?_, hnear, ?_⟩
  · unfold L
    rw [(diag_graphs α 0).1, mul_zero, hα.initial]
    rfl
  · unfold R
    rw [(diag_graphs α 0).2, mul_zero, hα.initial]
    rfl
  intro y z hy hz
  have hbox : box (L y,R z) (y,z) := by
    constructor
    · linarith [hnear y z hy hz]
    · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      unfold smallHeight at hy hz
      exact max_le (by dsimp; linarith) (by dsimp; linarith)
  have hu := height_param hy
  have hv := height_param hz
  have hleft := f.ref_left hr (hα.range _ hu) hbox (diag_graphs α y).1.symm
    (by rw [diag_height])
  have hright := f.ref_right hr (hα.range _ hv) hbox (diag_graphs α z).2.symm
    (by rw [diag_height])
  constructor
  · have h := hα.left hu (by norm_num [diagonal])
    rw [hleft, show diagonal.a.1 + diagonal.b.1 * (1024*y) = y by
      change 0 + 1/1024 * (1024*y) = y
      ring] at h
    exact h
  · have h := hα.right hv (by norm_num [diagonal])
    rw [hright, show diagonal.a.2 + diagonal.b.2 * (1024*z) = z by
      change 0 + 1/1024 * (1024*z) = z
      ring] at h
    exact h

end Frame

end Billiards.Optics
