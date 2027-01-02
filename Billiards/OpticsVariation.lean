module

public import Billiards.OpticsComplexPaired
public import Billiards.OpticsZeroReference

@[expose] public section

/-!
# Stability under variation of the cap radius

For fixed endpoint coordinates the incoming and outgoing chords change
by at most twice the modulus of the cap radius from their values at
zero. The resulting uniform bound for the holomorphic pair gives a
second application of the same disk estimates.
-/

noncomputable section

open Set

namespace Billiards.Optics.CRow

variable {ε L : ℝ} (H : Scope ε L)

include H in
theorem Scope.zero_shift {ρ : ℂ} {x y : Point}
    (hρ : ‖ρ‖ < ε) (hx : ‖x-center‖ < ε) (hy : ‖y‖ < ε) :
    ‖Scheme.limit.field ρ x y - Scheme.limit.field 0 x y‖ ≤
      constant ε L * (2*‖ρ‖) := by
  let z := (ρ,bases x y)
  let u := ((0:ℂ),bases x y)
  have hz : z ∈ region ε := in_region hρ hx hy
  have hu : u ∈ region ε := in_region (by rw [norm_zero]; exact H.pos) hx hy
  have hb (s : Layout) : ‖ρ • normal s 0 z‖ ≤ 2*‖ρ‖ := by
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((H.radius.solve s hz).bound 0) (norm_nonneg _)
  have ha : ‖incoming left 0 z - incoming left 0 u‖ ≤ 2*‖ρ‖ := by
    change ‖(z.2.1 + ρ • normal left 0 z) - (z.2.1 + (0:ℂ) • normal left 0 u)‖ ≤ _
    rw [zero_smul,add_sub_add_left_eq_sub,sub_zero]
    exact hb _
  have hc : ‖outgoing right 0 z - outgoing right 0 u‖ ≤ 2*‖ρ‖ := by
    change ‖-(z.2.2 + ρ • normal right 0 z) - -(z.2.2 + (0:ℂ) • normal right 0 u)‖ ≤ _
    rw [zero_smul,neg_sub_neg,add_sub_add_left_eq_sub,zero_sub,norm_neg]
    exact hb _
  rw [Prod.norm_def]
  exact max_le ((H.lip _ _ (H.inside_in left 0 hz) (H.inside_in left 0 hu)).trans
      (mul_le_mul H.le_const ha (norm_nonneg _) (by linarith [H.one_le])))
    ((H.lip _ _ (H.inside_out right 0 hz) (H.inside_out right 0 hu)).trans
      (mul_le_mul H.le_const hc (norm_nonneg _) (by linarith [H.one_le])))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Frame E} {ρ : ℝ} {hr : |ρ| ≤ (1:ℝ)/1024}

theorem Planar.compare_zero (h : Planar f) (H : Scope ε L)
    {v : Window} (hv : Fits v ε L) (hr' : |ρ| < ε) {α β : ℝ → Pair}
    (hα : v.Solution (f.refField hr) α) (hβ : v.Solution (f.refField zero_radius) β) :
    ∃ F G : ℂ → ℂ, DiskErrors F G (constant ε L) v.b.1 v.b.2 (2*|ρ|) ∧
      ∀ t ∈ Ioo (-2:ℝ) 2,
        F t = (((α t).1 - (β t).1 : ℝ):ℂ) ∧
        G t = (((α t).2 - (β t).2 : ℝ):ℂ) := by
  have hρ : ‖(ρ:ℂ)‖ < ε := by simpa using hr'
  have h0 : |(0:ℝ)| < ε := by simpa using H.pos
  have h₀ : ‖((0:ℝ):ℂ)‖ < ε := by simpa using H.pos
  obtain ⟨p,hp,hP⟩ := (hv.picard H .limit hρ).exists_solution
  obtain ⟨q,hq,hQ⟩ := (hv.picard H .limit h₀).exists_solution
  have hdiff (z : ℂ) (hz : z ∈ disk) (x : Point) (hx : ‖x-embed v.x₀‖ ≤ ε/16) :
      ‖Scheme.limit.ode (ρ:ℂ) v z x - Scheme.limit.ode ((0:ℝ):ℂ) v z x‖ ≤
        constant ε L * (2*|ρ|) := by
    have hu : ‖x-center‖ < ε := by linarith [hv.side_bound hx,H.pos]
    simpa [Scheme.ode] using H.zero_shift hρ hu (hv.height_bound hz)
  have he := (hv.slope H .limit hρ).errors (by linarith [H.one_le])
    hv.left hv.right hdiff hp hq hP hQ
  have hp' := hv.compare H hr' .limit (f.ref_control hr)
    (fun _ _ hb hx hy => h.ref_field_eq H hr hr' hb hx hy) hα hp hP
  have hq' := hv.compare H h0 .limit (f.ref_control zero_radius)
    (fun _ _ hb hx hy => h.ref_field_eq H zero_radius h0 hb hx hy) hβ hq hQ
  refine ⟨_,_,he,?_⟩
  intro t ht
  simp [hp' t ht,hq' t ht,embed]

def centered (w : ℝ) (hw : 0 < w) (hb : w ≤ (1:ℝ)/4096) : SmallBeams where
  a := (0,0)
  b := (w,w)
  ha := by simp [Prod.norm_def]
  hb := by simpa [Prod.norm_def,abs_of_pos hw] using hb
  left_pos := hw
  right_pos := hw

theorem centered_eq {A B : ℝ → ℝ} (ha : f.Reference hr A B)
    (w : ℝ) (hw : 0 < w) (hb : w ≤ (1:ℝ)/4096) :
    ha.window (centered w hw hb) =
      f.zero_reference.window (centered w hw hb) := by
  simp [Frame.Reference.window,centered,ha.left_zero,ha.right_zero,left_initial,right_initial]

/-- Common disk for the two reference errors relative to the parabolas. -/
theorem Planar.reference_disks (h : Planar f) (H : Scope ε L)
    {A B : ℝ → ℝ} (ha : f.Reference hr A B) (hs : |ρ| < ε)
    {w : ℝ} (hw : 0 < w) (hb : w ≤ size ε L) :
    ∃ F G : ℂ → ℂ, DiskErrors F G (constant ε L) w w (2*|ρ|) ∧
      ∀ t ∈ Ioo (-2:ℝ) 2,
        F t = ((A (w*t) - leftGraph (w*t) : ℝ):ℂ) ∧
        G t = ((B (w*t) - rightGraph (w*t) : ℝ):ℂ) := by
  have hb' : w ≤ (1:ℝ)/4096 := hb.trans (min_le_left _ _)
  let I := centered w hw hb'
  have hi : Fits (ha.window I) ε L := H.fits ha I
    (by simpa [I,centered,Prod.norm_def] using H.size_pos.le)
    (by simpa [I,centered,Prod.norm_def,abs_of_pos hw] using hb)
  have hβ := f.zero_reference.sampled I
  rw [← centered_eq ha w hw hb'] at hβ
  obtain ⟨F,G,hd,he⟩ := h.compare_zero H hi hs (ha.sampled I) hβ
  exact ⟨F,G,hd,fun t ht => by simpa [SmallBeams.sample,I,centered] using he t ht⟩

end Billiards.Optics.CRow
