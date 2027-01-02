module

public import Billiards.Contacts

/-!
# Completion of two optical arcs and two circular caps

We use an implicit strictly convex defining function. Its gradient is
nonzero along the whole boundary and the second derivative is positive
in every nonzero direction. The two input side graphs need only be
defined and smooth on neighborhoods of the short arcs.
-/

@[expose] public section
noncomputable section
namespace Billiards.Rounding
open Set Optics Entropy
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  {f : Frame E} {ρ δ : ℝ}

def RegularOval (O : Oval E) : Prop :=
  ∃ F : E → ℝ, Positive F ∧ F 0 < 1 ∧ O.body = domain F ∧
    (∀ x, x ∈ frontier O.body ↔ F x = 1) ∧
    (∀ x ∈ frontier O.body, gradient F x ≠ 0) ∧
    (∀ x ∈ frontier O.body, O.normal x = dir (gradient F x))

def collar (hδ : 0 < δ) : Collar := ⟨δ,2*δ,hδ,by linarith⟩

theorem complete (plane : Full f) (hr : 0 < ρ) (hs : ρ ≤ 1/1024)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/64)
    {L R : ℝ → ℝ} (hl : Arc (collar hδ) L) (hr' : Arc (collar hδ) (-R))
    (nearL : ∀ y ∈ Ioo (-δ) δ, |L y + 1| + |y| ≤ 1/64)
    (nearR : ∀ y ∈ Ioo (-δ) δ, |R y - 1| + |y| ≤ 1/64) :
    ∃ O : Oval E, RegularOval O ∧ O.Circular f.vertical ρ ∧
      (∀ y ∈ Ioo (-δ) δ, f.coord (L y) y ∈ frontier O.body) ∧
      (∀ y ∈ Ioo (-δ) δ, f.coord (R y) y ∈ frontier O.body) := by
  let A := hl.wall
  let B := hr'.wall
  let C := (cap_arc hr hs).wall
  let F := field f A B C
  have hf : Positive F := field_positive plane A B C
  have hc : IsCompact (domain F) := hf.compact (bounded plane A B C)
  have h₀ : F 0 < 1 := origin A B C f
  let O := hf.oval hc h₀
  refine ⟨O,⟨F,hf,h₀,rfl,fun _ ↦ ⟨hf.boundary,hf.frontier_mem h₀⟩,
    fun _ h ↦ hf.regular h₀ (hf.boundary h),fun _ _ ↦ rfl⟩,?_,?_,?_⟩
  · intro i u hu hy
    exact hf.frontier_mem h₀ (cap_level A B plane hr hs i u hu hy)
  · intro y hy
    have hy' : |y| ≤ δ := (abs_lt.mpr hy).le
    have hx := abs_le.mp (show |L y+1| ≤ 1/64 by linarith [nearL y hy,abs_nonneg y])
    apply hf.frontier_mem h₀
    apply side_contact
    · rw [X,f.coord_h,abs_le]
      constructor <;> linarith [hx.1,hx.2]
    · rw [Y,f.coord_v]
      linarith
    · left
      rw [X,Y,f.coord_h,f.coord_v]
      exact (hl.exact_on hy').symm
  · intro y hy
    have hy' : |y| ≤ δ := (abs_lt.mpr hy).le
    have hx := abs_le.mp (show |R y-1| ≤ 1/64 by linarith [nearR y hy,abs_nonneg y])
    apply hf.frontier_mem h₀
    apply side_contact
    · rw [X,f.coord_h,abs_le]
      constructor <;> linarith [hx.1,hx.2]
    · rw [Y,f.coord_v]
      linarith
    · right
      rw [X,Y,f.coord_h,f.coord_v]
      change R y = -extendGraph (collar hδ) (-R) y
      rw [hr'.exact_on hy',Pi.neg_apply,neg_neg]

end Billiards.Rounding
