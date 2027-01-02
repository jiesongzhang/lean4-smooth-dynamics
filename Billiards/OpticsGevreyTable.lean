module

public import Billiards.OpticsGevreyRouting
public import Billiards.OpticsGevreyOval

@[expose] public section

/-!
# One table in every Gevrey class strictly above the analytic class

A single oval with an immersed, simple, periodic boundary realizes the
whole matching. Its two coordinate functions satisfy the Gevrey estimate
on every compact angle interval, for all s > 1. The construction gives
the actual billiard flight family, with a larger collision count.
-/

noncomputable section
open Set

namespace Billiards.Optics.Gevrey

open Entropy Coding Rounding Restart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {f : Frame E} {ρ : ℝ} {δ : ℝ} {A B : ℝ → ℝ}

namespace Seal

set_option maxHeartbeats 500000 in
theorem install (plane : Full f) (hr : 0 < ρ) (hs : |ρ| ≤ 1/1024)
    {hδ : 0 < δ} (hδ' : δ ≤ 1/64)
    (p : Prepared hδ A B) (hA : OnStrip δ A) (hB : OnStrip δ B) :
    ∃ O : Oval E, RegularOval O ∧ Regular f O ∧ Installed (p.sides f hs) O := by
  have hu := (le_abs_self ρ).trans hs
  let L := wall p.left
  let R := wall p.right
  let C := wall (cap_arc hr hu)
  let F := field f L R C
  have hf : Positive F := field_positive plane L R C
  have hc : IsCompact (domain F) := hf.compact (bounded plane L R C)
  have h₀ : F 0 < 1 := origin L R C f
  let O := hf.oval hc h₀
  have hg : Regular f O := Seal.closed plane hf h₀ hc
    (wall_global p.left hA.jets) (wall_global p.right hB.jets.neg)
    (wall_global (cap_arc hr hu) (cap_jets hr))
  have capH : O.Circular f.vertical ρ := by
    intro i u hu' hy
    exact hf.frontier_mem h₀ (cap_level L R plane hr hu i u hu' hy)
  refine ⟨O,⟨F,hf,h₀,rfl,fun _ => ⟨hf.boundary,hf.frontier_mem h₀⟩,
    fun _ h => hf.regular h₀ (hf.boundary h),fun _ _ => rfl⟩,hg,?_⟩
  apply Installed.of_graphs (L := A) (R := B) (S := p.sides f hs) plane hr capH (fun _ _ => rfl) (fun _ _ => rfl)
  · intro y hy
    have hy' : |y| ≤ δ := (abs_lt.mpr hy).le
    have hx := abs_le.mp (show |A y+1| ≤ 1/64 by linarith [p.nearL y hy,abs_nonneg y])
    apply hf.frontier_mem h₀
    apply side_contact
    · rw [X,f.coord_h,abs_le]
      constructor <;> linarith [hx.1,hx.2]
    · rw [Y,f.coord_v]
      linarith
    · left
      rw [X,Y,f.coord_h,f.coord_v]
      exact (exact_on p.left hy').symm
  · intro y hy
    have hy' : |y| ≤ δ := (abs_lt.mpr hy).le
    have hx := abs_le.mp (show |B y-1| ≤ 1/64 by linarith [p.nearR y hy,abs_nonneg y])
    apply hf.frontier_mem h₀
    apply side_contact
    · rw [X,f.coord_h,abs_le]
      constructor <;> linarith [hx.1,hx.2]
    · rw [Y,f.coord_v]
      linarith
    · right
      rw [X,Y,f.coord_h,f.coord_v]
      change B y = -extendGraph (collar hδ) (-B) y
      rw [exact_on p.right hy',Pi.neg_apply,neg_neg]

end Seal

/-- Realization by a single simultaneous Gevrey oval. -/
theorem realization (plane : Full f) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ τ →
      ∀ {Q Γ : Type} {blank : Γ} (P : Parameters Γ Q blank δ) (T : Table Q Γ) (m : ℕ),
      ∃ (M : ℕ) (O : Oval E) (S : SideCurves f δ) (G : Flow.Family O f δ (P.beams T)),
        m ≤ M ∧ RegularOval O ∧ Regular f O ∧ Installed S O ∧
        ∀ i, G.n i = 2*(M+2^((Gluing.level P T i)^2))+1 := by
  obtain ⟨ε,L,H⟩ := CRow.scope_exists
  have he := H.pos
  have hk : 0 < CRow.constant ε L := by linarith [H.one_le]
  have hw := H.size_pos
  have ht : CRow.size ε L ≤ (1:ℝ)/4096 := min_le_left _ _
  let ρ := min (min ((1:ℝ)/1024) (ε/2)) (CRow.size ε L / (4096*CRow.constant ε L))
  have hp : 0 < ρ := by unfold ρ; positivity
  have hh : ρ ≤ min ((1:ℝ)/1024) (ε/2) := min_le_left _ _
  have hr : |ρ| ≤ (1:ℝ)/1024 := by rw [abs_of_pos hp]; exact (le_min_iff.mp hh).1
  have hs : |ρ| < ε := by rw [abs_of_pos hp]; linarith [(le_min_iff.mp hh).2]
  have hρ : CRow.constant ε L * |ρ| ≤ CRow.size ε L / 4096 := by
    have hu : ρ ≤ CRow.size ε L / (4096*CRow.constant ε L) := min_le_right _ _
    rw [le_div_iff₀ (by positivity : 0 < 4096*CRow.constant ε L)] at hu
    rw [abs_of_pos hp]
    linarith
  obtain ⟨A,B,ha⟩ := f.exists_reference hr
  refine ⟨CRow.size ε L / 8,by positivity,?_⟩
  intro δ hδ hu Q Γ blank P T m
  obtain ⟨hl,hr'⟩ := Gluing.placements P T hδ
  obtain ⟨M,u,v,p,hM,hU,hV,served⟩ := solve (planar_of_full plane) H ha hs hρ hδ hu
    (P.beams T) (P.beams_fit T) (Gluing.level P T) hl hr' m
  obtain ⟨O,ho,hg,hi⟩ := Seal.install plane hp hr (by linarith) p hU hV
  let G := hi.family (by linarith) (P.beams T) (fun i => last M (Gluing.level P T i))
    (fun _ => odd _ _)
    (fun i _ hx => (P.beams_fit T i).1 (Coding.Beam.mem_enlarged _ (Coding.Beam.point_mem _ hx)))
    (fun i _ hx => (P.beams_fit T i).2 (Coding.Beam.mem_enlarged _ (Coding.Beam.point_mem _ hx)))
    served
  refine ⟨M,O,_,G,hM,ho,hg,hi,?_⟩
  intro i
  change last M (Gluing.level P T i) + 1 + 1 = _
  rw [count]

theorem plane_tables :
    ∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ τ →
      ∀ {Q Γ : Type} {blank : Γ} (P : Parameters Γ Q blank δ) (T : Table Q Γ),
      ∃ O : Oval Plane, RegularOval O ∧ Regular standardFrame O ∧
        Nonempty (BeamReturn (P.beams T) (Ioo (-δ) δ) (Billiards.physical O)) := by
  obtain ⟨τ,hτ,h⟩ := realization standardFrame_full
  refine ⟨τ,hτ,?_⟩
  intro δ hδ hu Q Γ blank P T
  obtain ⟨_,O,_,G,_,ho,hg,_,_⟩ := h δ hδ hu P T 1
  exact ⟨O,ho,hg,⟨G.beamReturn⟩⟩

end Billiards.Optics.Gevrey
