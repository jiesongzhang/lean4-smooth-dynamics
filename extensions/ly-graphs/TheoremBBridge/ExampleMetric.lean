import TheoremBBridge.ExamplePlane

/-!
# A projective distance from rank-one projections

The matrix is stored by columns, with the affine denominator coordinate
first. The induced metric gives the original quotient topology. This
allows us to compare the chart estimates with ambient distances without
ever measuring points at infinity by affine coordinates.
-/

open Manifold Set Filter Topology
open scoped Topology Manifold ContDiff
open InvariantGraphs.ExampleProjective InvariantGraphs.ExampleVertical

namespace LedrappierYoung.CatModel
noncomputable section

abbrev Columns := H × H × H

def sqLength (v : H) := v.2 ^ 2 + v.1.1 ^ 2 + v.1.2 ^ 2

theorem sq_pos {v : H} (hv : v ≠ 0) : 0 < sqLength v := by
  by_contra! h
  apply hv
  unfold sqLength at h
  have ha := sq_nonneg v.2
  have hb := sq_nonneg v.1.1
  have hc := sq_nonneg v.1.2
  ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> nlinarith

def col (v : H) (a : ℝ) := (a / sqLength v) • v

def columns (v : H) : Columns := (col v v.2, col v v.1.1, col v v.1.2)

theorem sq_smul (v : H) (c : ℝ) :
    sqLength (c • v) = c ^ 2 * sqLength v := by
  simp only [sqLength, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
  ring

theorem col_smul {v : H} (hv : v ≠ 0) {c : ℝ} (hc : c ≠ 0) (a : ℝ) :
    col (c • v) (c * a) = col v a := by
  have hd := (sq_pos hv).ne'
  rw [col, col, sq_smul, smul_smul]
  congr 1
  field_simp

def projector (z : Plane) : Columns := columns z.rep

theorem projector_mk (v : H) (hv : v ≠ 0) :
    projector (Projectivization.mk ℝ v hv) = columns v := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  rw [projector, ← hc]
  change columns ((c : ℝ) • v) = columns v
  simp only [columns, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, col_smul hv c.ne_zero]

theorem continuous_projector : Continuous projector := by
  rw [Projectivization.continuous_iff]
  have h : (projector ∘ Projectivization.mk' ℝ : {v : H // v ≠ 0} → Columns) =
      (fun z => columns z.val) := funext fun z => projector_mk z.val z.property
  rw [h]
  have hd (z : {v : H // v ≠ 0}) : sqLength z.val ≠ 0 := (sq_pos z.property).ne'
  have hs : Continuous sqLength := by unfold sqLength; fun_prop
  have hg : Continuous (fun z : {v : H // v ≠ 0} => sqLength z.val) :=
    hs.comp continuous_subtype_val
  unfold columns col
  fun_prop (disch := exact hd _)

theorem injective_projector : Function.Injective projector := by
  intro z w h
  by_contra hn
  have hz {a b : ℝ} (he : col z.rep a = col w.rep b) : a = 0 := by
    by_contra ha
    apply hn
    rw [← z.mk_rep, ← w.mk_rep]
    refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
      ⟨(a / sqLength z.rep)⁻¹ * (b / sqLength w.rep), ?_⟩
    unfold col at he
    rw [mul_smul, ← he, inv_smul_smul₀ (div_ne_zero ha (sq_pos z.rep_ne_zero).ne')]
  exact z.rep_ne_zero (Prod.ext (Prod.ext (hz (congrArg (fun p => p.2.1) h))
    (hz (congrArg (fun p => p.2.2) h))) (hz (congrArg Prod.fst h)))

theorem projector_embedding : IsEmbedding projector :=
  (continuous_projector.isClosedEmbedding injective_projector).isEmbedding

scoped instance : MetricSpace Plane := IsEmbedding.comapMetricSpace projector projector_embedding

theorem dist_projector (z w : Plane) :
    dist z w = dist (projector z) (projector w) := rfl

theorem projector_embed (v : V) : projector (embed v) = columns (v,1) :=
  projector_mk _ (affine_ne_zero v)

end
end LedrappierYoung.CatModel
