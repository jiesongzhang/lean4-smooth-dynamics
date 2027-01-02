module

public import Billiards.OpticsComplexReal
public import Billiards.OpticsLocal

@[expose] public section

/-!
# Real graph errors on a common complex disk

The complex ODE construction now uses the proved slope estimates for
the circular mirrors. No analyticity or holomorphic extension hypothesis
is made on the real solution. The two normalized error functions have
the exponential factor 2^(-(d+1)), with d+1 the number of cap impacts.
-/

noncomputable section

open Set Filter Topology

namespace Billiards.Optics.CRow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Frame E} (h : Planar f)
    {ε L : ℝ} (H : Scope ε L) {v : Window} (hv : Fits v ε L)
    {ρ : ℝ} (hr : |ρ| ≤ (1:ℝ)/1024) (hr' : |ρ| < ε)

include h H hv hr' in
theorem Planar.solution_disks {d : ℕ} (hd : d%2 = 1) {α β : ℝ → Pair}
    (hα : v.Solution (f.finiteField hr d) α) (hβ : v.Solution (f.refField hr) β) :
    ∃ F G : ℂ → ℂ, DiskErrors F G (constant ε L) v.b.1 v.b.2 (1/2^(d+1)) ∧
      ∀ t ∈ Ioo (-2:ℝ) 2,
        F t = (((α t).1 - (β t).1 : ℝ):ℂ) ∧
        G t = (((α t).2 - (β t).2 : ℝ):ℂ) := by
  have hρ : ‖(ρ:ℂ)‖ < ε := by simpa using hr'
  obtain ⟨p,hp,hP⟩ := (hv.picard H (.finite d) hρ).exists_solution
  obtain ⟨q,hq,hQ⟩ := (hv.picard H .limit hρ).exists_solution
  have he := (hv.slope H (.finite d) hρ).errors (by linarith [H.one_le])
    hv.left hv.right (hv.decay H hρ hd) hp hq hP hQ
  have hp' := hv.compare H hr' (.finite d) (f.finite_control hr d)
    (fun _ _ hb hx hy => h.finite_field_eq H hr hr' hb hx hy d) hα hp hP
  have hq' := hv.compare H hr' .limit (f.ref_control hr)
    (fun _ _ hb hx hy => h.ref_field_eq H hr hr' hb hx hy) hβ hq hQ
  refine ⟨_,_,he,?_⟩
  intro t ht
  simp [hp' t ht,hq' t ht,embed]

/-- Agreement over an open parameter interval gives equality of germs
at every physical height there, including both ends of the beam. -/
theorem local_eq {P Q : ℝ → ℝ} {a b : ℝ} (hb : 0 < b)
    (h : ∀ u ∈ Ioo (-2:ℝ) 2, P (a+b*u) = Q (a+b*u))
    {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2) :
    P =ᶠ[𝓝 (a+b*t)] Q := by
  have hc : Continuous (fun y : ℝ => (y-a)/b) := by fun_prop
  have he : (a+b*t-a)/b = t := by rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hb.ne']
  have hu : (fun y : ℝ => (y-a)/b) (a+b*t) ∈ Ioo (-2:ℝ) 2 := by
    change (a+b*t-a)/b ∈ _
    rw [he]
    exact ht
  filter_upwards [hc.continuousAt (isOpen_Ioo.mem_nhds hu)] with y hy
  have hm := h ((y-a)/b) hy
  rw [mul_div_cancel₀ _ hb.ne', add_sub_cancel] at hm
  exact hm

omit [CompleteSpace E] in
theorem beam_congr {d : ℕ} {P Q U V : ℝ → ℝ} (hl : 0 < v.b.1) (hu : 0 < v.b.2)
    (hb : f.Beam ρ d v P Q)
    (he : ∀ t ∈ Ioo (-2:ℝ) 2,
      U (v.a.1+v.b.1*t) = P (v.a.1+v.b.1*t) ∧
      V (v.a.2+v.b.2*t) = Q (v.a.2+v.b.2*t)) :
    f.Beam ρ d v U V := by
  have h0 := he 0 (by constructor <;> norm_num)
  simp only [mul_zero,add_zero] at h0
  refine ⟨h0.1.trans hb.1,h0.2.trans hb.2.1,?_⟩
  intro t ht
  have h₁ := local_eq hl (a := v.a.1) (P := U) (Q := P) (fun _ h => (he _ h).1) ht
  have h₂ := local_eq hu (a := v.a.2) (P := V) (Q := Q) (fun _ h => (he _ h).2) ht
  obtain ⟨p,q,hp,hq,hpath⟩ := hb.2.2 t ht
  refine ⟨p,q,hp.congr_of_eventuallyEq h₁,hq.congr_of_eventuallyEq h₂,?_⟩
  dsimp only
  rw [(he t ht).1, (he t ht).2]
  exact hpath

theorem unscale_real (F : ℂ → ℂ) (a t : ℝ) {b : ℝ} (hb : 0 < b) :
    unscale F a b (↑(a+b*t) : ℂ) = F t := by
  have hn : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold unscale
  push_cast
  rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hn]

/-- The precise interface used for cutting off the two graph errors. -/
theorem Planar.beam_disks (h : Planar f) (H : Scope ε L)
    {A B : ℝ → ℝ} (ha : f.Reference hr A B) (hs : |ρ| < ε)
    (I : SmallBeams) (hi : Fits (ha.window I) ε L) {d : ℕ} (hd : d%2 = 1) :
    ∃ F G : ℂ → ℂ,
      DiskErrors F G (constant ε L) I.b.1 I.b.2 (1/2^(d+1)) ∧
      f.Beam ρ d (ha.window I)
        (fun y => A y + (unscale F I.a.1 I.b.1 y).re)
        (fun z => B z + (unscale G I.a.2 I.b.2 z).re) := by
  obtain ⟨α,hα⟩ := f.paired_ode hr d (ha.window I)
  obtain ⟨F,G,he,heq⟩ := h.solution_disks H hi hr hs hd hα (ha.sampled I)
  refine ⟨F,G,he,?_⟩
  apply beam_congr hi.left hi.right (f.beam_solution hr hd _ hi.left hi.right hα)
  intro t ht
  obtain ⟨hl,hu⟩ := heq t ht
  change A (I.a.1+I.b.1*t) + (unscale F I.a.1 I.b.1 ↑(I.a.1+I.b.1*t)).re =
      physical (fun u => (α u).1) I.a.1 I.b.1 (I.a.1+I.b.1*t) ∧
    B (I.a.2+I.b.2*t) + (unscale G I.a.2 I.b.2 ↑(I.a.2+I.b.2*t)).re =
      physical (fun u => (α u).2) I.a.2 I.b.2 (I.a.2+I.b.2*t)
  rw [unscale_real _ _ _ I.left_pos,unscale_real _ _ _ I.right_pos,hl,hu,
    physical_value _ _ _ I.left_pos.ne',physical_value _ _ _ I.right_pos.ne']
  simp [SmallBeams.sample]

end Billiards.Optics.CRow
