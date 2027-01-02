module

public import Billiards.EntropyMotion

/-!
# Position in the continuous suspension

The elapsed time since the previous collision is determined by the
observed position and velocity. This proves that the suspension has no
extra phase points over the physical trajectories. The position alone
is continuous, including at the identified faces.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy.FlightBase

open Billiards.Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {K : Set (E × E)} (R : FlightBase O.collision K)
  (h : R.Physical)
include h

theorem base_on_boundary (x : K) : x.val.1 ∈ frontier O.body := by
  have hb := (h _ (R.back.maps x.property)).boundary
  rwa [R.back.right _ x.property] at hb

theorem le_elapsed {x y : K} {s t : ℝ}
    (hs : s ∈ Set.Ico 0 (R.roof x.val)) (ht : t ∈ Set.Ico 0 (R.roof y.val))
    (he : advance x.val s = advance y.val t) : s ≤ t := by
  by_contra! hl
  have hh := (h _ x.property).inside (s-t) (sub_pos.mpr hl) (by linarith [hs.2, ht.1])
  have eq := congrArg (fun p => advance p (-t)) he
  change advance (advance x.val s) (-t) = advance (advance y.val t) (-t) at eq
  rw [← advance_add, ← advance_add, add_neg_cancel, advance_zero, ← sub_eq_add_neg] at eq
  rw [eq] at hh
  exact (R.base_on_boundary h y).2 hh

theorem observe_injective : Function.Injective R.observe := by
  intro z w he
  obtain ⟨x, s, hs, rfl⟩ := R.every_phase z
  obtain ⟨y, t, ht, rfl⟩ := R.every_phase w
  rw [R.observe_at x hs, R.observe_at y ht] at he
  have est : t = s := le_antisymm (R.le_elapsed h ht hs he.symm) (R.le_elapsed h hs ht he)
  subst t
  have eq := congrArg (fun p => advance p (-s)) he
  change advance (advance x.val s) (-s) = advance (advance y.val s) (-s) at eq
  rw [← advance_add, ← advance_add, add_neg_cancel, advance_zero, advance_zero] at eq
  rw [show x = y from Subtype.ext eq]

theorem position_at (x : K) {s : ℝ} (hs : s ∈ Set.Icc 0 (R.roof x.val)) :
    (R.observe (R.flow s (R.basePoint x))).1 = (advance x.val s).1 := by
  rcases hs.2.eq_or_lt with eq | lt
  · rw [eq, (R.first_return x).1, R.observe_base]
    exact (h _ x.property).endpoint.symm
  rw [R.observe_at x ⟨hs.1,lt⟩]

theorem position_continuous : Continuous (fun z : R.band => (R.observe z).1) := by
  let _ : CompactSpace R.patch := isCompact_iff_compactSpace.mp R.compact_patch
  let x (p : R.patch) : K := ⟨p.val.1,p.property.1⟩
  let q (p : R.patch) := R.flow p.val.2 (R.basePoint (x p))
  have cx : Continuous x := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have cq : Continuous q :=
    R.flow.cont'.comp ((continuous_snd.comp continuous_subtype_val).prodMk
      (R.base_continuous.comp cx))
  have surj : Function.Surjective q := by
    intro z
    obtain ⟨u, t, ht, rfl⟩ := R.every_phase z
    exact ⟨⟨(u.val,t), u.property, ht.1, ht.2.le⟩,rfl⟩
  have image : q '' Set.univ = Set.univ := by rw [Set.image_univ, Set.range_eq_univ.mpr surj]
  rw [← continuousOn_univ, ← image]
  apply continuousOn_compact_image isCompact_univ cq.continuousOn
  have c : Continuous (fun p : R.patch => (advance p.val.1 p.val.2).1) := by
    unfold advance
    fun_prop
  exact c.continuousOn.congr (fun p _ => R.position_at h (x p) p.property.2)

end Billiards.Entropy.FlightBase
