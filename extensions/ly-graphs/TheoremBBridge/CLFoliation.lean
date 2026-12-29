import TheoremBBridge.CLFlow

/-!
# Product coordinates for the lifted center foliation

The plane where the center coordinate vanishes is a global cross section.
The flow parameter is exactly the center coordinate, regardless of which
of the two adjacent spectral gaps is smaller.
-/

open Filter Set
open scoped Topology

namespace LedrappierYoung.StrongArc.Cone.Center
noncomputable section

variable {r : Fin 3 → ℝ} {ρ δ K : ℝ} {F : Coeff ≃ₜ Coeff}

abbrev Plane := {x : Coeff // x 1 = 0}

def foot (G : Gap r ρ δ K) (H : Chords F r δ) (x : Coeff) : Plane :=
  ⟨graph G H x (-(x 1)),by rw [graph_height,add_neg_cancel]⟩

variable (G : Gap r ρ δ K) (H : Chords F r δ)
include G H

theorem foot_continuous : Continuous (foot G H) :=
  ((graph_continuous G H).comp
    (continuous_id.prodMk (continuous_apply 1).neg)).subtype_mk _

theorem foot_graph (x : Coeff) (s : ℝ) :
    foot G H (graph G H x s) = foot G H x := by
  apply Subtype.ext
  change graph G H (graph G H x s) (-(graph G H x s 1)) = graph G H x (-(x 1))
  rw [graph_height,graph_add,show s + -(x 1 + s) = -(x 1) by ring]

theorem graph_foot (x : Coeff) :
    graph G H (foot G H x) (x 1) = x := by
  change graph G H (graph G H x (-(x 1))) (x 1) = x
  rw [graph_add,neg_add_cancel,graph_zero]

theorem foot_plane (x : Plane) : foot G H x = x := by
  apply Subtype.ext
  change graph G H x (-(x.val 1)) = x
  rw [x.property,neg_zero,graph_zero]

theorem foot_eq_iff (x y : Coeff) :
    foot G H x = foot G H y ↔ Tracks F ρ x y := by
  constructor
  · intro he
    have hx := (graph_tracks G H x (-(x 1))).symm
    change Tracks F ρ (foot G H x) x at hx
    rw [he] at hx
    exact hx.symm.trans (graph_tracks G H y _).symm G.rate
  intro h
  rw [← graph_unique G H h,foot_graph]

/-- The continuous center foliation on the cover is a product. -/
def product (G : Gap r ρ δ K) (H : Chords F r δ) : Coeff ≃ₜ Plane × ℝ where
  toFun x := (foot G H x,x 1)
  invFun q := graph G H q.1 q.2
  left_inv := graph_foot G H
  right_inv q := by
    dsimp
    rw [foot_graph,foot_plane,graph_height,q.1.property,zero_add]
  continuous_toFun := (foot_continuous G H).prodMk (continuous_apply _)
  continuous_invFun := by
    have h : Continuous (fun q : Plane × ℝ => (q.1.val,q.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    simpa only [Function.comp_def] using (graph_continuous G H).comp h

theorem product_flow (x : Coeff) (s : ℝ) :
    product G H (graph G H x s) = (foot G H x,x 1 + s) := by
  change (foot G H (graph G H x s),graph G H x s 1) = _
  rw [foot_graph,graph_height]

/-- The relative orbit equivalence relation descends to an actual homeomorphism. -/
def leafMap (G : Gap r ρ δ K) (H : Chords F r δ) : Plane ≃ₜ Plane where
  toFun x := foot G H (F x)
  invFun x := foot G H (F.symm x)
  left_inv x := by
    change foot G H (F.symm (foot G H (F x))) = x
    have h := (graph_tracks G H (F x) (-(F x 1))).inverse G.rate
    rw [F.symm_apply_apply] at h
    exact ((foot_eq_iff G H _ _).mpr h).symm.trans (foot_plane G H x)
  right_inv x := by
    change foot G H (F (foot G H (F.symm x))) = x
    have h := (graph_tracks G H (F.symm x) (-(F.symm x 1))).map G.rate
    rw [F.apply_symm_apply] at h
    exact ((foot_eq_iff G H _ _).mpr h).symm.trans (foot_plane G H x)
  continuous_toFun := (foot_continuous G H).comp (F.continuous.comp continuous_subtype_val)
  continuous_invFun := (foot_continuous G H).comp (F.symm.continuous.comp continuous_subtype_val)

theorem leafMap_semiconj :
    Function.Semiconj (foot G H) F (leafMap G H) := by
  intro x
  exact (foot_eq_iff G H _ _).mpr ((graph_tracks G H x _).map G.rate)

end
end LedrappierYoung.StrongArc.Cone.Center
