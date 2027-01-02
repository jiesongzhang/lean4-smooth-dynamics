module

public import Billiards.OpticsComplexDisks

@[expose] public section

/-!
# Uniform scale for all optical branches

The common reference graphs have slopes at most one. A single positive
size bound on offsets and widths therefore ensures the ODE hypotheses
for every finite branch, independently of the number of cap impacts.
-/

noncomputable section

open Set

namespace Billiards.Optics.CRow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Frame E} {ρ : ℝ} {hr : |ρ| ≤ (1:ℝ)/1024} {A B : ℝ → ℝ}

theorem reference_size (h : f.Reference hr A B) (I : SmallBeams) :
    ‖(h.window I).x₀ - centers‖ ≤ ‖I.a‖ := by
  have hc (u : ℝ) (hu : u ∈ Ioo (-(1:ℝ)/512) (1/512)) :
      HasDerivAt (fun y => (A y,B y)) (f.refField hr (A u,B u) (u,u)) u := by
    have hk : smallHeight u := abs_lt.mpr (by simpa [neg_div] using hu)
    have hp := h.equations u u hk hk
    exact hp.1.prodMk hp.2
  have hm (u : ℝ) (hu : |u| ≤ ‖I.a‖) : ‖(A u,B u)-centers‖ ≤ ‖I.a‖ := by
    have hx : u ∈ Ioo (-(1:ℝ)/512) (1/512) := by
      obtain ⟨hl,hk⟩ := abs_le.mp hu
      constructor <;> linarith [I.ha]
    have hz : (0:ℝ) ∈ Ioo (-(1:ℝ)/512) (1/512) := by constructor <;> norm_num
    have he := (convex_Ioo (-(1:ℝ)/512) (1/512)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => (hc v hv).hasDerivWithinAt)
      (fun v _ => (f.ref_control hr).bound (A v,B v) (v,v)) hz hx
    rw [h.left_zero,h.right_zero,sub_zero,Real.norm_eq_abs,one_mul] at he
    exact he.trans hu
  exact reassemble_pair ((A I.a.1,B I.a.1)-centers) ((A I.a.2,B I.a.2)-centers) ‖I.a‖
    (hm I.a.1 (pair_fst I.a)) (hm I.a.2 (pair_snd I.a))

def size (ε L : ℝ) := min ((1:ℝ)/4096) (ε/(64 * constant ε L))

variable {ε L : ℝ} (H : Scope ε L)

include H in
theorem Scope.size_pos : 0 < size ε L := by
  have he := H.pos
  have hl : 0 < constant ε L := by linarith [H.one_le]
  unfold size
  positivity

include H in
theorem Scope.fits (h : f.Reference hr A B) (I : SmallBeams)
    (ha : ‖I.a‖ ≤ size ε L) (hb : ‖I.b‖ ≤ size ε L) :
    Fits (h.window I) ε L := by
  have hl : 0 < constant ε L := by linarith [H.one_le]
  have hk (u : Pair) (hu : ‖u‖ ≤ size ε L) :
      constant ε L * ‖u‖ ≤ ε/64 ∧ ‖u‖ ≤ ε/64 := by
    have ht := (le_min_iff.mp hu).2
    rw [le_div_iff₀ (by positivity : 0 < 64*constant ε L)] at ht
    have hw : constant ε L * ‖u‖ ≤ ε/64 := by linarith
    exact ⟨hw,(le_mul_of_one_le_left (norm_nonneg u) H.one_le).trans hw⟩
  have h₁ := hk _ ha
  have h₂ := hk _ hb
  refine ⟨I.left_pos,I.right_pos,?_,?_,?_⟩
  · linarith [reference_size h I,H.pos]
  · change ‖I.a‖ + 2*‖I.b‖ < ε
    linarith [H.pos]
  · change constant ε L * (I.b.1+I.b.2) ≤ ε/32
    have hw : I.b.1 + I.b.2 ≤ 2*‖I.b‖ := by
      linarith [pair_fst I.b, pair_snd I.b, le_abs_self I.b.1, le_abs_self I.b.2]
    linarith [mul_le_mul_of_nonneg_left hw hl.le]

/-- One pair of reference sides, with a common error coefficient and a
common scale for all sufficiently small windows and all odd d. The two
holomorphic errors refer to the common normalized parameter. -/
theorem Planar.paired (h : Planar f) (H : Scope ε L)
    (hr : |ρ| ≤ (1:ℝ)/1024) (hr' : |ρ| < ε) :
    ∃ (A B : ℝ → ℝ) (ha : f.Reference hr A B),
      ∀ I : SmallBeams, ‖I.a‖ ≤ size ε L → ‖I.b‖ ≤ size ε L →
        2*constant ε L*(I.b.1+I.b.2) ≤ (1:ℝ)/2 ∧
        ∀ d : ℕ, d%2 = 1 → ∃ F G : ℂ → ℂ,
          DiskErrors F G (constant ε L) I.b.1 I.b.2 (1/2^(d+1)) ∧
          f.Beam ρ d (ha.window I)
            (fun y => A y + (unscale F I.a.1 I.b.1 y).re)
            (fun z => B z + (unscale G I.a.2 I.b.2 z).re) := by
  obtain ⟨A,B,ha⟩ := f.exists_reference hr
  refine ⟨A,B,ha,?_⟩
  intro I hu hv
  have hi := H.fits ha I hu hv
  constructor
  · have hw : constant ε L * (I.b.1+I.b.2) ≤ ε/32 := hi.width
    linarith [H.small]
  · exact fun _ hd => h.beam_disks hr H ha hr' I hi hd

end Billiards.Optics.CRow
