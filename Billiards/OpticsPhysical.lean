module

public import Billiards.OpticsField

@[expose] public section

/-!
# Exact local beam realization

This is a real local statement. The side graphs are defined and differentiable
over the enlarged beam intervals. At their prescribed endpoints and at all
d+1 intermediate cap impacts the polygon has the required reflection law.
No global completion or assertion about first returns is used here.
-/

noncomputable section

open Set
open scoped InnerProductSpace

namespace Billiards.Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Frame

/-- A single polygon between two side points with specified slopes. -/
def Reflects (f : Frame E) (ρ : ℝ) (d : ℕ) (A B : E) (p q : ℝ) : Prop :=
  ∃ (a : Endpoint f.vertical) (b : Endpoint f.vertical.opp) (P : ℤ → E),
    a.pt = A ∧ b.pt = B ∧ a.IsPath b ρ d P ∧
    let u := dir (P 0 - A)
    let w := dir (B - P d)
    ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ 0 ≤ ⟪u,f.H⟫_ℝ ∧ 0 ≤ ⟪w,f.H⟫_ℝ ∧
    bounce (-f.H) (dir (-f.H - u)) = u ∧
    bounce w (dir (w + f.H)) = -f.H ∧
    ⟪u+f.H,f.tangent p⟫_ℝ = 0 ∧ ⟪w+f.H,f.tangent q⟫_ℝ = 0

/-- An entire family of parallel rays, with two graphs for all parameters. -/
def Beam (f : Frame E) (ρ : ℝ) (d : ℕ) (v : Window) (L R : ℝ → ℝ) : Prop :=
  L v.a.1 = v.x₀.1 ∧ R v.a.2 = v.x₀.2 ∧
  ∀ t ∈ Ioo (-2:ℝ) 2,
    let y := v.a.1 + v.b.1*t
    let z := v.a.2 + v.b.2*t
    ∃ p q : ℝ, HasDerivAt L p y ∧ HasDerivAt R q z ∧
      f.Reflects ρ d (f.coord (L y) y) (f.coord (R z) z) p q

variable [CompleteSpace E] {ρ : ℝ} {d : ℕ}

theorem Ports.reflects {f : Frame E} (p : Ports f) (hr : |ρ| ≤ (1:ℝ)/1024)
    (hd : d%2 = 1) :
    f.Reflects ρ d p.A.pt p.B.pt (p.slopes hr d).1 (p.slopes hr d).2 := by
  refine ⟨p.A, p.B, f.vertical.impact ρ (p.chain hr d), rfl, rfl,
    p.A.isPath p.B hd hr (p.solved hr d), ?_⟩
  dsimp only
  rw [← p.u_eq hr d, ← p.w_eq hr d hd]
  have hl := f.side_reflections (p.u_forward hr d) (p.u_unit hr d)
  have hu := f.side_reflections (p.w_forward hr d) (p.w_unit hr d)
  exact ⟨p.u_unit hr d, p.w_unit hr d, p.u_forward hr d, p.w_forward hr d,
    hl.1, hu.2.1, hl.2.2, hu.2.2⟩

theorem profile_reflects (f : Frame E) (hr : |ρ| ≤ (1:ℝ)/1024) (hd : d%2 = 1)
    {x y : Pair} (h : box x y) :
    f.Reflects ρ d (f.coord x.1 y.1) (f.coord x.2 y.2)
      (f.finiteField hr d x y).1 (f.finiteField hr d x y).2 := by
  unfold finiteField
  rw [f.field_in _ h]
  exact (f.points x y h).reflects hr hd

theorem beam_solution (f : Frame E) (hr : |ρ| ≤ (1:ℝ)/1024) (hd : d%2 = 1)
    (v : Window) (hl : 0 < v.b.1) (hu : 0 < v.b.2) {α : ℝ → Pair}
    (hα : v.Solution (f.finiteField hr d) α) :
    f.Beam ρ d v (physical (fun t => (α t).1) v.a.1 v.b.1)
      (physical (fun t => (α t).2) v.a.2 v.b.2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [physical, hα.initial]
  · simp [physical, hα.initial]
  intro t ht
  refine ⟨_, _, hα.left ht hl.ne', hα.right ht hu.ne', ?_⟩
  have hy : (v.height t).1 = v.a.1 + v.b.1*t := by
    change v.a.1 + t*v.b.1 = _
    rw [mul_comm]
  have hz : (v.height t).2 = v.a.2 + v.b.2*t := by
    change v.a.2 + t*v.b.2 = _
    rw [mul_comm]
  rw [physical_value _ _ _ hl.ne', physical_value _ _ _ hu.ne', ← hy, ← hz]
  exact f.profile_reflects hr hd (hα.range t ht)

/-- Local paired side graphs for an even chain of arbitrary length d+1.
The initial horizontal positions can be prescribed independently in the
fixed neighborhood. Both widths may be arbitrarily small. -/
theorem beam_exists (f : Frame E) (hr : |ρ| ≤ (1:ℝ)/1024) (hd : d%2 = 1)
    (v : Window) (hl : 0 < v.b.1) (hu : 0 < v.b.2) :
    ∃ L R : ℝ → ℝ, f.Beam ρ d v L R := by
  obtain ⟨α,hα⟩ := f.paired_ode hr d v
  exact ⟨_, _, f.beam_solution hr hd v hl hu hα⟩

end Frame

end Billiards.Optics
