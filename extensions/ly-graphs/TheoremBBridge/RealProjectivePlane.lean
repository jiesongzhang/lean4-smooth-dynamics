import Mathlib.Topology.Algebra.Projectivization
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Topology of the projective fiber of a three-dimensional frame

We use Mathlib's quotient by all nonzero scalars. The sphere maps onto
the quotient and the equivalence relation is closed, as one sees by
testing all two-row minors. No orientation or global section is chosen.
-/

open Filter Set Topology
open scoped LinearAlgebra.Projectivization

namespace LedrappierYoung.RealPlane
noncomputable section

abbrev V := Fin 3 → ℝ
abbrev P := ℙ ℝ V
abbrev V₀ := {v : V // v ≠ 0}

theorem axis {v : V} (hv : v ≠ 0) : ∃ i, v i ≠ 0 := by
  by_contra! h
  exact hv (funext h)

/-- A total map with an arbitrary value at zero. All geometric
statements about its fibers are restricted to nonzero vectors. -/
def line (v : V) : P :=
  if hv : v ≠ 0 then Projectivization.mk ℝ v hv else Projectivization.mk ℝ (1 : V) one_ne_zero

theorem line_mk {v : V} (hv : v ≠ 0) : line v = Projectivization.mk ℝ v hv :=
  dite_eq_left hv

@[simp] theorem line_rep (z : P) : line z.rep = z := by
  rw [line_mk z.rep_ne_zero, Projectivization.mk_rep]

theorem same_line {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    line v = line w ↔ ∃ t : ℝ, t • w = v := by
  rw [line_mk hv, line_mk hw, Projectivization.mk_eq_mk_iff']

theorem continuousAt_line {v : V} (hv : v ≠ 0) : ContinuousAt line v := by
  have ho : IsOpen ({v : V | v ≠ 0}) := isOpen_ne_fun continuous_id continuous_const
  have h : Continuous (fun u : V₀ => line u.1) := by
    have he : (fun u : V₀ => line u.1) = Projectivization.mk' ℝ :=
      funext fun u => line_mk u.2
    rw [he]
    exact Projectivization.continuous_mk'
  exact (continuousOn_iff_continuous_domRestrict.mpr h).continuousAt (ho.mem_nhds hv)

theorem minors (v w : V₀) :
    Projectivization.mk' ℝ v = Projectivization.mk' ℝ w ↔
      ∀ i j, v.val i * w.val j = w.val i * v.val j := by
  rw [Projectivization.mk'_eq_mk, Projectivization.mk'_eq_mk, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨t, ht⟩ i j
    rw [← ht]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  intro h
  obtain ⟨j, hj⟩ := axis w.property
  refine ⟨v.val j / w.val j, ?_⟩
  funext i
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hj, h, mul_comm]

scoped instance t2 : T2Space P := by
  apply (t2Space_iff_of_isOpenQuotientMap
    (Projectivization.isOpenQuotientMap_mk' (K := ℝ) (V := V))).mpr
  simp only [minors, ofPred_forall]
  have h₁ (i : Fin 3) : Continuous (fun x : V₀ × V₀ => x.1.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have h₂ (i : Fin 3) : Continuous (fun x : V₀ × V₀ => x.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq ((h₁ i).mul (h₂ j)) ((h₂ i).mul (h₁ j))

theorem range_sphere : line '' Metric.sphere (0 : V) 1 = univ := by
  apply eq_univ_of_forall
  intro z
  have hp := norm_pos_iff.mpr z.rep_ne_zero
  let v := ‖z.rep‖⁻¹ • z.rep
  have he : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
  refine ⟨v, by rw [Metric.mem_sphere, dist_zero_right, he], ?_⟩
  exact ((same_line (norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)) z.rep_ne_zero).mpr
    ⟨‖z.rep‖⁻¹, rfl⟩).trans (line_rep _)

scoped instance compact : CompactSpace P := by
  refine ⟨?_⟩
  rw [← range_sphere]
  exact (isCompact_sphere (0 : V) 1).image_of_continuousOn
    (fun x hx => (continuousAt_line (show x ≠ 0 from by
      intro h
      simp [h] at hx)).continuousWithinAt)

end
end LedrappierYoung.RealPlane
