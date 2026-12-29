module

public import PesinBridge.ExampleProjectiveChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Projective extension of the two affine fiber dynamics

An invertible homogeneous linear map on (u,v,w) sends (u,v,1) to
(a*u + p₁, b*v + p₂, 1). Projectivizing gives a homeomorphism of
the entire projective plane, jointly continuous in the translation
and the line. Both the map and its inverse preserve the affine chart.
-/

@[expose] public section

open Set Topology
open InvariantGraphs.ExampleVertical

namespace InvariantGraphs.ExampleProjective

noncomputable section

variable {a b : ℝ}

/-- A lift on all homogeneous vectors, including infinity. -/
def homogeneous (ha : 1 < a) (hb : 1 < b) (p : V) : H ≃ₗ[ℝ] H where
  toFun z := ((a * z.1.1 + p.1 * z.2, b * z.1.2 + p.2 * z.2), z.2)
  invFun z := (((z.1.1 - p.1 * z.2) / a, (z.1.2 - p.2 * z.2) / b), z.2)
  left_inv z := by
    have ha' := zero_lt_one.trans ha
    have hb' := zero_lt_one.trans hb
    ext <;> dsimp <;> field_simp <;> ring
  right_inv z := by
    have ha' := zero_lt_one.trans ha
    have hb' := zero_lt_one.trans hb
    ext <;> dsimp <;> field_simp <;> ring
  map_add' u v := by ext <;> dsimp <;> ring
  map_smul' r u := by ext <;> simp <;> ring

theorem continuous_homogeneous (ha : 1 < a) (hb : 1 < b) :
    Continuous (fun z : V × H => homogeneous ha hb z.1 z.2) := by
  change Continuous (fun z : V × H =>
    ((a * z.2.1.1 + z.1.1 * z.2.2, b * z.2.1.2 + z.1.2 * z.2.2), z.2.2))
  fun_prop

theorem continuous_homogeneous_symm (ha : 1 < a) (hb : 1 < b) :
    Continuous (fun z : V × H => (homogeneous ha hb z.1).symm z.2) := by
  change Continuous (fun z : V × H =>
    (((z.2.1.1 - z.1.1 * z.2.2) / a, (z.2.1.2 - z.1.2 * z.2.2) / b), z.2.2))
  fun_prop

/-- Projectivization commutes with inversion. -/
theorem projective_left_inv (L : H ≃ₗ[ℝ] H) :
    Function.LeftInverse (Projectivization.map L.symm.toLinearMap L.symm.injective)
      (Projectivization.map L.toLinearMap L.injective) := by
  intro w
  induction w using Projectivization.ind with
  | h v hv =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
      ⟨1, (one_smul ℝ v).trans (L.symm_apply_apply v).symm⟩

/-- The product of the identity with the projective quotient map is an
open quotient map. This lets us handle parameters and lines together. -/
theorem continuous_projective {Y : Type*} [TopologicalSpace Y]
    (L : Y → H ≃ₗ[ℝ] H) (hc : Continuous (fun z : Y × H => L z.1 z.2)) :
    Continuous (fun z : Y × Plane =>
      Projectivization.map (L z.1).toLinearMap (L z.1).injective z.2) := by
  rw [← (IsOpenQuotientMap.id.prodMap Projectivization.isOpenQuotientMap_mk').continuous_comp_iff]
  have h : Continuous (fun z : Y × {v : H // v ≠ 0} => L z.1 z.2.val) :=
    hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  exact Projectivization.continuous_mk h
    (fun z => (L z.1).map_ne_zero_iff.mpr z.2.property)

/-- Projective dynamics with prescribed expansion rates and translation. -/
def action (ha : 1 < a) (hb : 1 < b) (p : V) : Plane ≃ₜ Plane :=
  let L := homogeneous ha hb p
  { toFun := Projectivization.map L.toLinearMap L.injective
    invFun := Projectivization.map L.symm.toLinearMap L.symm.injective
    left_inv := projective_left_inv L
    right_inv := projective_left_inv L.symm
    continuous_toFun := Projectivization.continuous_map L.injective
      ((continuous_homogeneous ha hb).comp (continuous_const.prodMk continuous_id))
    continuous_invFun := Projectivization.continuous_map L.symm.injective
      ((continuous_homogeneous_symm ha hb).comp (continuous_const.prodMk continuous_id)) }

theorem continuous_action (ha : 1 < a) (hb : 1 < b) :
    Continuous (fun z : V × Plane => action ha hb z.1 z.2) :=
  continuous_projective (homogeneous ha hb) (continuous_homogeneous ha hb)

theorem continuous_action_symm (ha : 1 < a) (hb : 1 < b) :
    Continuous (fun z : V × Plane => (action ha hb z.1).symm z.2) :=
  continuous_projective (fun p => (homogeneous ha hb p).symm) (continuous_homogeneous_symm ha hb)

@[simp] theorem action_embed (ha : 1 < a) (hb : 1 < b) (p v : V) :
    action ha hb p (embed v) = embed (step a b p v) := by
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
  refine ⟨1, ?_⟩
  rw [one_smul]
  change (step a b p v, (1:ℝ)) = ((a * v.1 + p.1 * 1, b * v.2 + p.2 * 1), (1:ℝ))
  simp [step]

@[simp] theorem action_symm_embed (ha : 1 < a) (hb : 1 < b) (p v : V) :
    (action ha hb p).symm (embed v) =
      embed ((v.1 - p.1) / a, (v.2 - p.2) / b) := by
  apply (action ha hb p).injective
  rw [Homeomorph.apply_symm_apply, action_embed]
  apply congrArg embed
  have ha' := zero_lt_one.trans ha
  have hb' := zero_lt_one.trans hb
  ext <;> simp [step] <;> field_simp <;> ring

def orbit (ha : 1 < a) (hb : 1 < b) (p : ℕ → V) : ℕ → Plane → Plane
  | 0 => id
  | n+1 => action ha hb (p n) ∘ orbit ha hb p n

theorem orbit_embed (ha : 1 < a) (hb : 1 < b) (p : ℕ → V) (n : ℕ) (v : V) :
    orbit ha hb p n (embed v) = embed (ExampleVertical.iterate a b p n v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit, Function.comp_apply, ih, action_embed, ExampleVertical.iterate,
      Function.comp_apply]

theorem coords_orbit (ha : 1 < a) (hb : 1 < b) (p : ℕ → V) (n : ℕ) :
    (fun v => coords (orbit ha hb p n (embed v))) = ExampleVertical.iterate a b p n := by
  funext v
  rw [orbit_embed, coords_embed]

end

end InvariantGraphs.ExampleProjective
