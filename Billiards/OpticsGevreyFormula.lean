module

public import Billiards.OpticsGevreyClosure
public import Billiards.OpticsGevreyPower
public import Billiards.OpticsGevreyElementary
public import Billiards.OpticsGevreyField

/-!
# The Gevrey defining function

The walls, the clipping maps and the rounded maximum all use one common
transition. These estimates hold on arbitrary compact intervals.
-/

@[expose] public section
noncomputable section
open Set
open scoped ContDiff

namespace Billiards.Optics.Gevrey

theorem cap_jets {ρ : ℝ} (hr : 0 < ρ) :
    Jets {x | |x| ≤ (Rounding.capCollar hr).b} (Rounding.cap ρ) := by
  let S := {x : ℝ | |x| ≤ (Rounding.capCollar hr).b}
  have hs : IsCompact S := by
    let c := (Rounding.capCollar hr).b
    have he : S = Icc (-c) c := by
      ext x
      change |x| ≤ c ↔ -c ≤ x ∧ x ≤ c
      exact abs_le
    rw [he]
    exact isCompact_Icc
  let g := fun x : ℝ => ρ^2-x^2
  have hg : Jets S g := by
    simpa only [g,pow_two] using (const_jets S (ρ*ρ)).sub ((id_global S hs).mul (id_global S hs))
  have hu (x : ℝ) (hx : x ∈ S) : 0 < g x := by
    change |x| ≤ 8*ρ/15 at hx
    have hh := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at hh
    unfold g
    nlinarith
  have hp := power_jets (hs.image_of_continuousOn hg.continuousOn)
    (by rintro _ ⟨x,hx,rfl⟩; exact hu x hx) (by norm_num : |(1:ℝ)/2| ≤ 1)
  have ht := hp.comp hg hs (mapsTo_image g S)
  change Jets S (fun x => -1 - Real.sqrt (g x))
  simpa only [power,← Real.sqrt_eq_rpow] using (const_jets S (-1)).sub ht

namespace Seal

open Rounding

theorem clamp_global (J : Collar) : Global (clamp J) := by
  intro S hs
  apply Jets.of_deriv hs (clamp_smooth J)
  rw [show deriv (clamp J) = gate J from funext fun x => (clamp_deriv J x).deriv]
  exact (gate_all J).jets S

theorem wall_global {J : Collar} {g : ℝ → ℝ} (h : Arc J g)
    (hg : Jets {x | |x| ≤ J.b} g) : Global (wall h).g := by
  intro S hs
  change Jets S (extendGraph J g)
  apply Jets.of_deriv hs (extended_smooth h)
  rw [show deriv (extendGraph J g) = velocity J g from funext fun x => (extended_deriv h x).deriv]
  have hc := clamp_global J S hs
  exact (hg.diff.comp hc hs (fun x _ => clamp_range J x)).add
    (((id_global S hs).sub hc).div_const _)

theorem soft_global {r : ℝ} (hr : 0 < r) : Global (soft r) := by
  intro S hs
  apply Jets.of_deriv hs (soft_smooth r)
  rw [show deriv (soft r) = mixing r from funext fun x => (soft_deriv hr x).deriv]
  exact (transition_all.jets Set.univ).comp
    (((id_global S hs).div_const r).add (const_jets S offset)) hs (fun _ _ => mem_univ _)

theorem soft_diff {r : ℝ} (hr : 0 < r) : Global (deriv (soft r)) :=
  fun S hs => (soft_global hr S hs).diff

end Seal
end Billiards.Optics.Gevrey
