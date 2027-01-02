module

public import Billiards.OpticsLocal

@[expose] public section

/-!
# The zero-radius reference solution

The focus identities identify the reference system, including the
semi-infinite chains at zero radius, with the explicit parabolas.
This solution supplies an anchor for comparison of second derivatives.
-/

noncomputable section

namespace Billiards.Optics

theorem focus_gt : 2 < focus := by
  nlinarith [focus_sq,focus_pos]

theorem focus_lt : focus < 3 := by
  nlinarith [focus_sq]

theorem leftGraph_small {y : ℝ} (hy : smallHeight y) :
    |leftGraph y - -1| ≤ (1:ℝ)/256 := by
  have he : leftGraph y - -1 = (y-2)*y/(2*focus) := by
    have hp := focus_pos
    unfold leftGraph
    field_simp
    linarith [focus_sq]
  have hb : |y| ≤ (1:ℝ)/512 := le_of_lt hy
  rw [he,abs_div,abs_mul,abs_of_pos (by linarith [focus_pos] : 0 < 2*focus),
    div_le_iff₀ (by linarith [focus_pos] : 0 < 2*focus)]
  have hu : |y-2| ≤ 3 := by
    have ht := abs_le.mp hb
    rw [abs_le]
    constructor <;> linarith
  linarith [mul_le_mul hu hb (abs_nonneg y) (by norm_num),focus_gt]

theorem rightGraph_small {z : ℝ} (hz : smallHeight z) :
    |rightGraph z - 1| ≤ (1:ℝ)/256 := by
  have hl : smallHeight (-z) := by simpa [smallHeight] using hz
  rw [rightGraph,show -leftGraph (-z) - 1 = -(leftGraph (-z) - -1) by ring,abs_neg]
  exact leftGraph_small hl

theorem parabola_size {y z : ℝ} (hy : smallHeight y) (hz : smallHeight z) :
    ‖(leftGraph y,rightGraph z)-centers‖ ≤ (1:ℝ)/256 := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (leftGraph_small hy) (rightGraph_small hz)

theorem zero_radius : |(0:ℝ)| ≤ (1:ℝ)/1024 := by norm_num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem Frame.zero_reference (f : Frame E) :
    f.Reference zero_radius leftGraph rightGraph := by
  refine ⟨left_initial,right_initial,fun _ _ => parabola_size,?_⟩
  intro y z hy hz
  have hb : box (leftGraph y,rightGraph z) (y,z) := by
    constructor
    · linarith [parabola_size hy hz]
    · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      unfold smallHeight at hy hz
      apply max_le
      · change |y| ≤ _
        linarith
      · change |z| ≤ _
        linarith
  rw [refField, f.field_in _ hb]
  let p := f.points (leftGraph y,rightGraph z) (y,z) hb
  have h₁ : p.A.uLimit zero_radius = dir (f.V - f.coord (leftGraph y) y) := by
    rw [Endpoint.uLimit,chord,zero_smul,add_zero]
    rfl
  have h₂ : p.B.wLimit zero_radius = dir (f.coord (rightGraph z) z - -f.V) := by
    rw [Endpoint.wLimit,chord,zero_smul,add_zero,dir_flip (f.coord (rightGraph z) z)]
    rfl
  change HasDerivAt leftGraph (f.slope (p.A.uLimit zero_radius)) y ∧
    HasDerivAt rightGraph (f.slope (p.B.wLimit zero_radius)) z
  rw [h₁,h₂]
  exact ⟨f.left_ode _,f.right_ode _⟩

end Billiards.Optics
