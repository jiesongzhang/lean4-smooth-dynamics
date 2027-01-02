module

public import Billiards.RestartAnalyticRay

/-!
# Persistence of a transverse crossing

A section is an open piece of an affine hyperplane. In the plane it may
be an open segment. Solving the scalar equation for the time to this
hyperplane gives a persistent crossing on the same flight. This yields
an upper bound on the number of impacts before the first return.
-/

@[expose] public section

noncomputable section
namespace Billiards.AnalyticObstruction

open Entropy Optics Filter
open scoped InnerProductSpace Topology

structure Section (E : Type*) [TopologicalSpace E] where
  normal : E
  cut : ℝ
  patch : Set E
  openPatch : IsOpen patch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Section.onLine (S : Section E) (p : E) : Prop :=
  ⟪p, S.normal⟫_ℝ = S.cut ∧ p ∈ S.patch

def Section.transverse (S : Section E) (v : E) : Prop := ⟪v, S.normal⟫_ℝ ≠ 0

namespace Rays

variable {O : Oval E} {v : E} (B : Rays O v) (S : Section E) (V : Set E)

/-- A crossing strictly between consecutive impacts. -/
def Cross (n : ℕ) (x : ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < B.d n x ∧ S.onLine (B.p n x + t • B.u n x)

/-- The first returning flight has its direction in the prescribed set.
Transversality of v rules out a new section hit before the first impact. -/
def Accepted (x : ℝ) : Prop :=
  x ∈ B.J ∧ S.onLine (B.p 0 x) ∧ B.p 0 x ∈ interior O.body ∧
    ∃ n : ℕ, 0 < n ∧ B.Cross S n x ∧ B.u n x ∈ V ∧
      ∀ i : ℕ, 0 < i → i < n → ¬ B.Cross S i x

variable {B S V}

theorem first_leg {x : ℝ} (hx : x ∈ B.J) (h : S.onLine (B.p 0 x))
    (hv : S.transverse v) : ¬ B.Cross S 0 x := by
  rintro ⟨t, ht, _, he, _⟩
  rw [inner_add_left, real_inner_smul_left, B.initial x hx, h.1] at he
  exact (mul_ne_zero ht.ne' hv) (by linarith)

theorem persists (A : B.Analytic) {x : ℝ} (hx : x ∈ B.J)
    {n : ℕ} (h : B.Cross S n x) (hv : S.transverse (B.u n x)) :
    ∀ᶠ y in 𝓝 x, B.Cross S n y := by
  obtain ⟨t, ht, hd, he, hu⟩ := h
  rw [inner_add_left, real_inner_smul_left] at he
  let w := fun y => ⟪B.u n y, S.normal⟫_ℝ
  let τ := fun y => (S.cut - ⟪B.p n y, S.normal⟫_ℝ) / w y
  have hp := (A.position n x hx).continuousAt
  have hvel := (A.velocity n x hx).continuousAt
  have htime := (A.time n x hx).continuousAt
  have hw : ContinuousAt w x := hvel.inner continuousAt_const
  have hw' : w x ≠ 0 := hv
  have hτ : ContinuousAt τ x :=
    (continuousAt_const.sub (hp.inner continuousAt_const)).div hw hw'
  have eq : τ x = t := by
    unfold τ
    rw [div_eq_iff hw']
    unfold w
    linarith
  have hs : ContinuousAt (fun y => B.p n y + τ y • B.u n y) x :=
    hp.add (hτ.smul hvel)
  have pos : 0 < τ x := eq.symm ▸ ht
  have gap : 0 < B.d n x - τ x := by linarith
  have hmem : B.p n x + τ x • B.u n x ∈ S.patch := by rwa [eq]
  filter_upwards [hτ.eventually (lt_mem_nhds pos),
    (htime.sub hτ).eventually (lt_mem_nhds gap), hw.eventually (isClosed_singleton.isOpen_compl.mem_nhds (show w x ∈ ({0} : Set ℝ)ᶜ from hw')),
    hs.eventually (S.openPatch.mem_nhds hmem)] with y hy hgap hne hpatch
  refine ⟨τ y, hy, sub_pos.mp hgap, ?_, hpatch⟩
  rw [inner_add_left, real_inner_smul_left]
  change _ + τ y * w y = S.cut
  rw [show τ y = (S.cut - ⟪B.p n y, S.normal⟫_ℝ) / w y from rfl, div_mul_cancel₀ _ hne]
  ring

end Rays
end Billiards.AnalyticObstruction
