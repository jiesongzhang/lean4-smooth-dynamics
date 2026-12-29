import TheoremBBridge.FamilyOffsets

/-!
# Past distances inside a single affine fiber

The compact chart constants may depend on the initial offsets and the
orbit parameter, but they are uniform along the negative trajectory.
-/

open Set Filter Topology Real Manifold
open scoped ContDiff Manifold
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open InvariantGraphs.ExampleVertical
open LedrappierYoung.CatModel

namespace LedrappierYoung.Fourier
noncomputable section

variable {a b c τ : ℝ}

def size (a b : ℝ) (n : ℕ) (w : V) : ℝ :=
  max (a⁻¹ ^ n * |w.1|) (b⁻¹ ^ n * |w.2|)

theorem contraction_size (ha : 1 < a) (hb : 1 < b) (n : ℕ) (w : V) :
    dist (0 : V) (contraction a b n w) = size a b n w := by
  have hp := zero_lt_one.trans ha
  have hq := zero_lt_one.trans hb
  simp [Prod.dist_eq,Real.dist_eq,contraction,size,abs_mul,
    abs_of_pos hp,abs_of_pos hq]

theorem small_power {s : ℝ} (hs : 1 < s) (n : ℕ) (t : ℝ) : s⁻¹ ^ n * |t| ≤ |t| :=
  mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hs.le)) (inv_le_one_of_one_le₀ hs.le))

theorem patch_past (d : Data) (ha : 1 < a) (hb : 1 < b) (i : Bool)
    (hl : (if i then b else a) < d.l) (x : X) (t : ℝ) (w : V) :
    let c := if i then b else a
    let F := extension d ha hb i
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ,
      let D := dist (F.symm^[n] (translated d i c x t)) (F.symm^[n] (point d i c x t w))
      size a b n w ≤ B * D ∧ D ≤ B * size a b n w := by
  let c := if i then b else a
  have hc : 1 < c := by cases i; exact ha; exact hb
  let f : (X × ℝ) × V → V := fun p =>
    axis i (value d c p.1.1 + translation d c p.1.1 p.1.2) + p.2
  have hf : Continuous f := (((continuous_axis i).comp
    (((continuous_value d hc).comp continuous_fst).add
      (Fourier.joint_translation d hc hl))).comp continuous_fst).add continuous_snd
  let R := max |w.1| |w.2|
  let S : Set ((X × ℝ) × V) := (univ ×ˢ Icc (-|t|) |t|) ×ˢ Metric.closedBall 0 R
  have hs : IsCompact S :=
    (isCompact_univ.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  obtain ⟨B,hB,h⟩ := compact_patch (hs.image hf)
  refine ⟨B,hB,fun n => ?_⟩
  let y := (base d.A).symm^[n] x
  let u := d.l⁻¹ ^ n * t
  have hp := zero_lt_one.trans d.expanding
  have hu : u ∈ Icc (-|t|) |t| := by
    apply abs_le.mp
    unfold u
    rw [abs_mul,abs_of_pos (by positivity : 0 < d.l⁻¹ ^ n)]
    exact small_power d.expanding n t
  have hv : contraction a b n w ∈ Metric.closedBall (0 : V) R := by
    rw [Metric.mem_closedBall,dist_comm,contraction_size ha hb]
    exact max_le_max (small_power ha n _) (small_power hb n _)
  have hm : (0:V) ∈ Metric.closedBall (0:V) R :=
    Metric.mem_closedBall_self (le_max_of_le_left (abs_nonneg _))
  have he := h _ ⟨_,⟨((y,u),0),⟨⟨mem_univ _,hu⟩,hm⟩,rfl⟩,rfl⟩
    _ ⟨_,⟨((y,u),contraction a b n w),⟨⟨mem_univ _,hu⟩,hv⟩,rfl⟩,rfl⟩
  have hd (v : V) : dist v (v + contraction a b n w) = size a b n w := by
    simpa only [add_zero,contraction_size ha hb] using
      dist_add_left v (0:V) (contraction a b n w)
  simp only [f,coords_embed,add_zero,hd] at he
  dsimp only
  rw [translated_past d ha hb i hl,point_past d ha hb i hl,Prod.dist_eq]
  simp only [point,translated,dist_self,max_eq_right dist_nonneg]
  exact he

end
end LedrappierYoung.Fourier
