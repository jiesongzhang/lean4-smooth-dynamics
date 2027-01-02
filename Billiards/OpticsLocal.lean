module

public import Billiards.OpticsMaster

@[expose] public section

/-!
# The local optical construction with common reference values

The theorem `Frame.local_beams` uses one pair of reference graphs for all
beam widths, positions and lengths. It gives exact reflection at the two
side graphs and the circular arcs, with explicit value and slope estimates.
-/

noncomputable section
open Set

namespace Billiards.Optics

structure SmallBeams where
  a : Pair
  b : Pair
  ha : ‖a‖ ≤ (1:ℝ)/4096
  hb : ‖b‖ ≤ (1:ℝ)/4096
  left_pos : 0 < b.1
  right_pos : 0 < b.2

namespace SmallBeams

variable (I : SmallBeams)

theorem heights {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2) :
    smallHeight (I.a.1 + I.b.1*t) ∧ smallHeight (I.a.2 + I.b.2*t) := by
  have h : |t| ≤ 2 := abs_le.mpr (Ioo_subset_Icc_self ht)
  have hl := mul_le_mul ((pair_fst I.b).trans I.hb) h (abs_nonneg t) (by norm_num)
  have hu := mul_le_mul ((pair_snd I.b).trans I.hb) h (abs_nonneg t) (by norm_num)
  rw [← abs_mul] at hl hu
  unfold smallHeight
  constructor
  · linarith [(pair_fst I.a).trans I.ha, abs_add_le I.a.1 (I.b.1*t)]
  · linarith [(pair_snd I.a).trans I.ha, abs_add_le I.a.2 (I.b.2*t)]

def sample (L R : ℝ → ℝ) (t : ℝ) : Pair :=
  (L (I.a.1 + I.b.1*t),R (I.a.2 + I.b.2*t))

end SmallBeams

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ρ : ℝ} {f : Frame E} {hr : |ρ| ≤ (1:ℝ)/1024} {L R : ℝ → ℝ}

namespace Frame.Reference

variable (h : f.Reference hr L R) (I : SmallBeams)

def window : Window where
  a := I.a
  b := I.b
  x₀ := (L I.a.1,R I.a.2)
  offsets := by linarith [I.ha]
  widths := by linarith [I.hb]
  initial := by
    have ht := I.heights (show (0:ℝ) ∈ Ioo (-2:ℝ) 2 by constructor <;> norm_num)
    simp only [mul_zero, add_zero] at ht
    exact h.away _ _ ht.1 ht.2

theorem sampled : (h.window I).Solution (f.refField hr) (I.sample L R) := by
  have hheight (t : ℝ) :
      (h.window I).height t = (I.a.1 + I.b.1*t,I.a.2 + I.b.2*t) := by
    change (I.a.1 + t*I.b.1,I.a.2 + t*I.b.2) = _
    rw [mul_comm t, mul_comm t]
  constructor
  · simp [SmallBeams.sample, window]
  · intro t ht
    obtain ⟨hy,hz⟩ := I.heights ht
    rw [hheight]
    constructor
    · unfold SmallBeams.sample
      linarith [h.away _ _ hy hz]
    · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      unfold smallHeight at hy hz
      apply max_le
      · change |I.a.1 + I.b.1*t| ≤ _
        linarith
      · change |I.a.2 + I.b.2*t| ≤ _
        linarith
  · intro t ht
    obtain ⟨hy,hz⟩ := I.heights ht
    obtain ⟨ha,hb⟩ := h.equations _ _ hy hz
    have hy' : HasDerivAt (fun u : ℝ => I.a.1 + I.b.1*u) I.b.1 t := by
      simpa only [mul_one] using (((hasDerivAt_id' t).const_mul I.b.1).const_add I.a.1)
    have hz' : HasDerivAt (fun u : ℝ => I.a.2 + I.b.2*u) I.b.2 t := by
      simpa only [mul_one] using (((hasDerivAt_id' t).const_mul I.b.2).const_add I.a.2)
    have H := (ha.comp t hy').prodMk (hb.comp t hz')
    rw [mul_comm _ I.b.1, mul_comm _ I.b.2] at H
    rw [Window.rhs, hheight]
    exact H

theorem sample_left : (h.window I).leftGraphOf (I.sample L R) = L := by
  funext y
  change L (I.a.1 + I.b.1*((y-I.a.1)/I.b.1)) = L y
  have := I.left_pos
  rw [show I.b.1*((y-I.a.1)/I.b.1) = y-I.a.1 by field_simp]
  congr 1
  ring

theorem sample_right : (h.window I).rightGraphOf (I.sample L R) = R := by
  funext z
  change R (I.a.2 + I.b.2*((z-I.a.2)/I.b.2)) = R z
  have := I.right_pos
  rw [show I.b.2*((z-I.a.2)/I.b.2) = z-I.a.2 by field_simp]
  congr 1
  ring

end Frame.Reference

/-- The real paired-beam theorem on a common interval with constants
independent of the widths and the number d+1 of circular reflections.
The estimates hold on an enlargement larger than one quarter at each end. -/
theorem Frame.local_beams (f : Frame E) (hr : |ρ| ≤ (1:ℝ)/1024) :
    ∃ (L R : ℝ → ℝ) (h : f.Reference hr L R),
      ∀ (d : ℕ), d%2 = 1 → ∀ I : SmallBeams, ∃ P Q : ℝ → ℝ,
        f.Beam ρ d (h.window I) P Q ∧
        OnBeam P L I.a.1 I.b.1 (((1:ℝ)/2)^(d+1)) ∧
        OnBeam Q R I.a.2 I.b.2 (((1:ℝ)/2)^(d+1)) := by
  obtain ⟨L,R,h⟩ := f.exists_reference hr
  refine ⟨L,R,h,?_⟩
  intro d hd I
  obtain ⟨α,hα⟩ := f.paired_ode hr d (h.window I)
  have hfg : ∀ x y, box x y →
      ‖f.finiteField hr d x y - f.refField hr x y‖ ≤ ((1:ℝ)/2)^(d+1) :=
    fun _ _ k => f.field_decay hr d hd k
  have hc := hα.compare (h.sampled I) (f.finite_control hr d)
    (by positivity : 0 ≤ ((1:ℝ)/2)^(d+1)) hfg I.left_pos I.right_pos
  rw [h.sample_left I, h.sample_right I] at hc
  exact ⟨(h.window I).leftGraphOf α, (h.window I).rightGraphOf α,
    f.beam_solution hr hd (h.window I) I.left_pos I.right_pos hα, hc⟩

end Billiards.Optics
