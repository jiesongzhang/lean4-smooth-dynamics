module

public import Billiards.DiskPatches
public import Billiards.EntropyScale
public import Billiards.Realization

/-!
# Simultaneous insertion at the scale of the shorter beam

The disk assumptions occur for one pair at a time. The conclusion is a
pair of global corrections, smooth at the accumulation heights, with a
common depth independent of the branch.
-/

@[expose] public section
noncomputable section
open scoped ContDiff Topology
open Filter
namespace Billiards.Gluing
open Coding Optics Restart

variable {A Q : Type} {blank : A} {δ : ℝ} (P : Parameters A Q blank δ) (T : Table Q A)

def level (i : Address Q A) := Entropy.beamScale ((P.beams T).src i) ((P.beams T).dst i)

theorem widths (i : Address Q A) :
    1 / (2:ℝ)^(level P T i) =
    min ((P.beams T).src i).width ((P.beams T).dst i).width := by
  let c := reprAt blank i
  have e₁ := Entropy.shorter_width P.alphabet P.label P.pos blank T
    (a := P.a) rfl P.radix c
  have e₂ := Entropy.matched_scale P.alphabet P.label P.pos blank T
    (a := P.a) rfl P.radix c
  simp only [c,address_reprAt] at e₁ e₂
  rw [one_div]
  exact (congrArg (fun n : ℕ ↦ ((2:ℝ)^n)⁻¹) e₂).trans e₁.symm

theorem placements (hδ : 0 < δ) :
    Placement (P.beams T).src (-δ) δ (level P T) ∧
    Placement (P.beams T).dst (-δ) δ (level P T) := by
  have inner (I : Beam) (h : I.enlarged ⊆ Set.Ioo (-δ) δ) :
      -δ ≤ I.left ∧ I.left + I.width ≤ δ := by
    have hh : I.lower ≤ I.upper := by unfold Beam.lower Beam.upper; linarith [I.pos]
    have ha := (h (Set.left_mem_Icc.mpr hh)).1
    have hb := (h (Set.right_mem_Icc.mpr hh)).2
    unfold Beam.lower at ha
    unfold Beam.upper at hb
    constructor <;> linarith [I.pos]
  exact ⟨⟨fun ⦃_ _⦄ e ↦ (P.beams T).src_sep e,by linarith,fun i ↦ (inner _ (P.beams_fit T i).1).1,
    fun i ↦ (inner _ (P.beams_fit T i).1).2, fun i ↦ (widths P T i).trans_le (min_le_left _ _)⟩,
    ⟨fun ⦃_ _⦄ e ↦ (P.beams T).dst_sep e,by linarith,fun i ↦ (inner _ (P.beams_fit T i).2).1,
    fun i ↦ (inner _ (P.beams_fit T i).2).2,fun i ↦ (widths P T i).trans_le (min_le_right _ _)⟩⟩

theorem finite_level [Finite Q] [Finite A] (N : ℕ) :
    {i | level P T i ≤ N}.Finite :=
  Entropy.finite_scales P.alphabet P.label P.pos blank T (a := P.a) rfl P.radix N

variable {ι : Type} {W : Matching ι} {l : ι → ℕ} {F G : ι → ℂ → ℂ}
  {L : ℝ} {M : ℕ}

structure Paired (W : Matching ι) (F G : ι → ℂ → ℂ) (L : ℝ) (M : ℕ) (l : ι → ℕ) : Prop where
  nonneg : 0 ≤ L
  size : ∀ i, 2*L*((W.src i).width + (W.dst i).width) ≤ (1:ℝ)/2
  disks : ∀ i, DiskErrors (F i) (G i) L (W.src i).width (W.dst i).width
    (1 / 2^(2*(M+(l i)^2)))

theorem Paired.estimates (h : Paired W F G L M l) :
    OnDisks W.src F (4*L) M l ∧ OnDisks W.dst G (4*L) M l := by
  have he (i : ι) (z : ℂ) (hz : ‖z‖ < 2) := (h.disks i).bound h.nonneg
    (W.src i).pos (W.dst i).pos (by positivity) (h.size i) hz
  have hp := h.nonneg
  refine ⟨⟨by positivity,fun i ↦ (h.disks i).left_hol,?_⟩,
    ⟨by positivity,fun i ↦ (h.disks i).right_hol,?_⟩⟩
  · intro i z hz
    exact (he i z hz).1.trans_eq (by ring)
  · intro i z hz
    exact (he i z hz).2.trans_eq (by ring)

theorem smooth_insertion (hδ : 0 < δ) (L : ℝ) {ε : ℝ} (he : 0 < ε) (m : ℕ) :
    ∃ M : ℕ, m ≤ M ∧ ∀ F G : Address Q A → ℂ → ℂ,
      Paired (P.beams T) F G L M (level P T) →
      ∃ U V : ℝ → ℝ, ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ V ∧
      (∀ k ≤ 2, ∀ x, ‖iteratedDeriv k U x‖ < ε ∧ ‖iteratedDeriv k V x‖ < ε) ∧
      (∀ i x, x ∈ ((P.beams T).src i).body →
        U =ᶠ[𝓝 x] errorAt ((P.beams T).src i) (F i)) ∧
      (∀ i x, x ∈ ((P.beams T).dst i).body →
        V =ᶠ[𝓝 x] errorAt ((P.beams T).dst i) (G i)) := by
  obtain ⟨M,hm,hs⟩ := choose_depth (patchCost (cost (4*L))) (δ- -δ) m he
  obtain ⟨a,b⟩ := placements P T hδ
  refine ⟨M,hm,?_⟩
  intro F G h
  obtain ⟨u,v⟩ := h.estimates
  exact ⟨_,_,u.smooth a,v.smooth b,fun k hk x ↦
    ⟨(u.all_derivatives a k x).trans_lt (hs k hk),(v.all_derivatives b k x).trans_lt (hs k hk)⟩,
    fun i _ ↦ u.exact_on a i,fun i _ ↦ v.exact_on b i⟩

end Billiards.Gluing
