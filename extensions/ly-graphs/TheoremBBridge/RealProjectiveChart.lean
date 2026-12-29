import TheoremBBridge.RealProjectivePlane
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# The affine charts of the real projective plane

A chart divides by one nonzero coordinate and deletes it. Its inverse
inserts 1 at the corresponding position. The coordinate ratio is
defined on the entire quotient, using division by zero off the chart.
-/

open Filter Set Topology Manifold
open scoped LinearAlgebra.Projectivization ContDiff Manifold

namespace LedrappierYoung.RealPlane
noncomputable section

abbrev U := Fin 2 → ℝ

def insert (i : Fin 3) (x : U) : V := Fin.insertNth (α := fun _ => ℝ) i 1 x

@[simp] theorem insert_self (i : Fin 3) (x : U) : insert i x i = 1 :=
  Fin.insertNth_apply_same _ _ _

@[simp] theorem insert_other (i : Fin 3) (x : U) (j : Fin 2) :
    insert i x (i.succAbove j) = x j := Fin.insertNth_apply_succAbove _ _ _ _

theorem insert_ne (i : Fin 3) (x : U) : insert i x ≠ 0 := by
  intro h
  exact one_ne_zero ((insert_self i x).symm.trans (congrFun h i))

theorem smooth_insert (i : Fin 3) : ContDiff ℝ ∞ (insert i) := by
  apply contDiff_pi.mpr
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp only [insert_self]
    exact contDiff_const
  intro j
  simp only [insert_other]
  exact contDiff_apply ℝ (fun _ => ℝ) j

def ratio (i : Fin 3) (v : V) : U := fun j => v (i.succAbove j) / v i

def coord (i : Fin 3) (z : P) : U := ratio i z.rep
def domain (i : Fin 3) : Set P := {z | z.rep i ≠ 0}

theorem rep_scale {v : V} (hv : v ≠ 0) : ∃ t : ℝ, t ≠ 0 ∧ (line v).rep = t • v := by
  obtain ⟨t, ht⟩ := (same_line (line v).rep_ne_zero hv).mp (line_rep (line v))
  refine ⟨t, ?_, ht.symm⟩
  rintro rfl
  rw [zero_smul] at ht
  exact (line v).rep_ne_zero ht.symm

theorem coord_line (i : Fin 3) {v : V} (hv : v ≠ 0) :
    coord i (line v) = ratio i v := by
  obtain ⟨t, ht, he⟩ := rep_scale hv
  ext j
  simp only [coord, ratio, he, Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ ht

theorem line_mem_domain (i : Fin 3) {v : V} (hv : v ≠ 0) :
    line v ∈ domain i ↔ v i ≠ 0 := by
  obtain ⟨t, ht, he⟩ := rep_scale hv
  simp [domain, he, ht]

theorem open_domain (i : Fin 3) : IsOpen (domain i) := by
  rw [← (Projectivization.isQuotientMap_mk' (K := ℝ) (V := V)).isOpen_preimage]
  have he : (Projectivization.mk' ℝ : V₀ → P) ⁻¹' domain i =
      {v : V₀ | v.val i ≠ 0} := by
    ext v
    rw [mem_preimage, Projectivization.mk'_eq_mk, ← line_mk v.property, line_mem_domain i v.property]
    rfl
  rw [he]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

theorem smooth_ratio (i : Fin 3) {v : V} (hv : v i ≠ 0) :
    ContDiffAt ℝ ∞ (ratio i) v := by
  refine contDiffAt_pi.mpr fun j => ?_
  exact (contDiff_apply ℝ (fun _ => ℝ) (i.succAbove j)).contDiffAt.div
    (contDiff_apply ℝ (fun _ => ℝ) i).contDiffAt hv

theorem continuous_coord (i : Fin 3) : ContinuousOn (coord i) (domain i) := by
  intro z hz
  let v : V₀ := ⟨z.rep, z.rep_ne_zero⟩
  have he : Projectivization.mk' ℝ v = z := Projectivization.mk_rep z
  refine ContinuousAt.continuousWithinAt ?_
  rw [← he]
  apply (Projectivization.isOpenQuotientMap_mk' (K := ℝ) (V := V)).continuousAt_comp_iff.mp
  have h : coord i ∘ (Projectivization.mk' ℝ : V₀ → P) = ratio i ∘ Subtype.val := by
    exact funext fun u => (congrArg (coord i) (line_mk u.property).symm).trans (coord_line i u.property)
  rw [h]
  have hv : ContinuousAt (fun u : V₀ => u.val) v := continuousAt_subtype_val
  exact (smooth_ratio i (v := v.val) hz).continuousAt.comp (f := fun u : V₀ => u.val) hv


theorem insert_ratio (i : Fin 3) {v : V} (hv : v i ≠ 0) :
    insert i (ratio i v) = (v i)⁻¹ • v := by
  funext k
  refine Fin.succAboveCases i ?_ (fun j => ?_) k
  · rw [insert_self, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hv]
  rw [insert_other, Pi.smul_apply, smul_eq_mul]
  exact div_eq_inv_mul _ _

theorem insert_coord (i : Fin 3) {z : P} (hz : z ∈ domain i) :
    line (insert i (coord i z)) = z := by
  refine ((same_line (insert_ne i _) z.rep_ne_zero).mpr ?_).trans (line_rep z)
  exact ⟨(z.rep i)⁻¹, (insert_ratio i (v := z.rep) hz).symm⟩

theorem coord_insert (i : Fin 3) (x : U) : coord i (line (insert i x)) = x := by
  rw [coord_line _ (insert_ne _ _)]
  ext j
  simp [ratio]

def chart (i : Fin 3) : OpenPartialHomeomorph P U where
  toFun := coord i
  invFun := line ∘ insert i
  source := domain i
  target := univ
  map_source' _ _ := mem_univ _
  map_target' x _ := (line_mem_domain i (insert_ne _ _)).mpr (by simp)
  left_inv' _ hx := insert_coord i hx
  right_inv' x _ := coord_insert i x
  open_source := open_domain i
  open_target := isOpen_univ
  continuousOn_toFun := continuous_coord i
  continuousOn_invFun x _ :=
    ((continuousAt_line (insert_ne i x)).comp (smooth_insert i).continuous.continuousAt).continuousWithinAt

def index (z : P) : Fin 3 := (axis z.rep_ne_zero).choose
theorem index_nonzero (z : P) : z.rep (index z) ≠ 0 := (axis z.rep_ne_zero).choose_spec

scoped instance atlasPlane : ChartedSpace U P where
  atlas := range chart
  chartAt z := chart (index z)
  mem_chart_source := index_nonzero
  chart_mem_atlas z := ⟨index z, rfl⟩

theorem smooth_transition (i j : Fin 3) (x : U) (h : line (insert i x) ∈ domain j) :
    ContDiffAt ℝ ∞ (coord j ∘ line ∘ insert i) x := by
  have hj := (line_mem_domain j (insert_ne i x)).mp h
  have he : coord j ∘ line ∘ insert i = ratio j ∘ insert i :=
    funext fun u => coord_line j (insert_ne i u)
  rw [he]
  exact (smooth_ratio j hj).comp _ (smooth_insert i).contDiffAt

scoped instance manifold : IsManifold 𝓘(ℝ, U) ∞ P := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ x hx
  exact (smooth_transition i j x hx.1.2).contDiffWithinAt

end
end LedrappierYoung.RealPlane
