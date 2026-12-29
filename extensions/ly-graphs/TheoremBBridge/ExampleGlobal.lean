import TheoremBBridge.ExampleCircle
import TheoremBBridge.ExampleAction
import PesinBridge.ExampleGraphs

/-!
# Two globally smooth projective skew products with different oscillation

These are the maps used for the two graph estimates, with their original
base and fiber. The smooth diffeomorphism structure includes the action
and its inverse at the line at infinity.
-/

open Manifold Set Filter Topology Real
open scoped Topology Manifold ContDiff
open InvariantGraphs.ExampleProjective InvariantGraphs.ExampleVertical
open InvariantGraphs.ExampleCat

namespace LedrappierYoung.CatModel
noncomputable section

local notation "R" => 𝓘(ℝ,ℝ)
local notation "BaseI" => (ModelWithCorners.prod R R)
local notation "TotalI" => (ModelWithCorners.prod BaseI 𝓘(ℝ,RealPlane.U))

theorem smooth_cat : ContMDiff BaseI BaseI ∞ cat := by
  intro x
  have h₁ : ContMDiffAt BaseI R ∞ Prod.fst x := contMDiffAt_fst
  have h₂ : ContMDiffAt BaseI R ∞ Prod.snd x := contMDiffAt_snd
  exact (plus (plus h₁ h₁) h₂).prodMk (plus h₁ h₂)

theorem smooth_cat_symm : ContMDiff BaseI BaseI ∞ cat.symm := by
  intro x
  have h₁ : ContMDiffAt BaseI R ∞ Prod.fst x := contMDiffAt_fst
  have h₂ : ContMDiffAt BaseI R ∞ Prod.snd x := contMDiffAt_snd
  exact (minus h₁ h₂).prodMk (minus (plus h₂ h₂) h₁)

theorem smooth_forcing : ContMDiff BaseI R ∞ ψ := by
  intro x
  have h : ContMDiffAt BaseI R ∞ Prod.fst x := contMDiffAt_fst
  obtain ⟨u,hu,he⟩ := lift_at h
  have hc : ContDiff ℝ ∞ (fun t : ℝ => cos (2 * π * t)) :=
    (contDiff_const.mul contDiff_id).cos
  apply ((contMDiff_iff_contDiff.mpr hc _).comp x hu).congr_of_eventuallyEq
  filter_upwards [he] with z hz
  change period.lift z.1 = cos (2 * π * u z)
  rw [← hz]
  rfl

theorem smooth_axis (i : Bool) : ContDiff ℝ ∞ (axis i) := by
  cases i
  · exact contDiff_id.prodMk contDiff_const
  · exact contDiff_const.prodMk contDiff_id

variable {a b : ℝ}

theorem smooth_system (ha : 1 < a) (hb : 1 < b) (i : Bool) :
    ContMDiff TotalI TotalI ∞ (system ha hb i) := by
  intro z
  have h₁ : ContMDiffAt TotalI BaseI ∞ Prod.fst z := contMDiffAt_fst
  have h₂ : ContMDiffAt TotalI 𝓘(ℝ,RealPlane.U) ∞ Prod.snd z := contMDiffAt_snd
  have hp := ((contMDiff_iff_contDiff.mpr (smooth_axis i)).comp smooth_forcing _).comp z h₁
  exact ((smooth_cat _).comp z h₁).prodMk (smooth_action ha hb hp h₂)

theorem smooth_system_symm (ha : 1 < a) (hb : 1 < b) (i : Bool) :
    ContMDiff TotalI TotalI ∞ (system ha hb i).symm := by
  intro z
  have h₁ : ContMDiffAt TotalI BaseI ∞ Prod.fst z := contMDiffAt_fst
  have h₂ : ContMDiffAt TotalI 𝓘(ℝ,RealPlane.U) ∞ Prod.snd z := contMDiffAt_snd
  have ht := (smooth_cat_symm _).comp z h₁
  have hp := ((contMDiff_iff_contDiff.mpr (smooth_axis i)).comp smooth_forcing _).comp z ht
  exact ht.prodMk (smooth_action_symm ha hb hp h₂)

def skewDiffeomorphism (ha : 1 < a) (hb : 1 < b) (i : Bool) :
    (X × Plane) ≃ₘ^∞⟮TotalI, TotalI⟯ (X × Plane) where
  toEquiv := (system ha hb i).toEquiv
  contMDiff_toFun := smooth_system ha hb i
  contMDiff_invFun := smooth_system_symm ha hb i

/-- The original quantitative graph properties, now for smooth diffeomorphisms
on the compact product. -/
theorem two_smooth_graphs (ha : 1 < a) (hab : a < b) (hb : b < lam) :
    ∃ F G : (X × Plane) ≃ₘ^∞⟮TotalI, TotalI⟯ (X × Plane),
      GraphProperties F.toHomeomorph (sectionMap false a) a b a ∧
      GraphProperties G.toHomeomorph (sectionMap true b) a b b ∧
      0 < exponent a ∧ exponent a < exponent b ∧ exponent b < 1 :=
  ⟨skewDiffeomorphism ha (ha.trans hab) false, skewDiffeomorphism ha (ha.trans hab) true,
    two_graphs ha hab hb⟩

end
end LedrappierYoung.CatModel
