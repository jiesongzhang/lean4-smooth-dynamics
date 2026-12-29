import TheoremBBridge.CJMetricCone

/-!
# Constant Euclidean inner products in bundle coordinates

In the trivialization centered at a fixed point, the prescribed form
is the Euclidean inner product for every nearby fiber. Its section of
the bundle of bilinear maps is therefore smooth on that neighborhood.
-/

open Set Filter Bundle
open scoped Topology Manifold ContDiff

namespace LedrappierYoung.SmoothMetric
noncomputable section

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)
local notation "T" => (fun x : M => TangentSpace I x)
local notation "B" => (fun x : M => Form (TangentSpace I x))

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1500000 in
theorem good_of_coordinates (x y : M) (hy : y ∈ (trivializationAt E T x).baseSet)
    {g : Form (TangentSpace I y)}
    (hg : ((trivializationAt (Form E) B x) ⟨y,g⟩).2 = innerSL ℝ) : Good g := by
  let e := trivializationAt E T x
  let L := e.continuousLinearEquivAt ℝ y hy
  refine of_equiv L fun v w => ?_
  have he := inCoordinates_apply_eq₂
    (F₁ := E) (F₂ := E) (F₃ := ℝ) (E₁ := T) (E₂ := T) (E₃ := Bundle.Trivial M ℝ)
    (ϕ := g) (v := L v) (w := L w) hy hy (by simp)
  change ((trivializationAt (Form E) B x) ⟨y,g⟩).2 (L v) (L w) = _ at he
  rw [hg] at he
  change inner ℝ (L v) (L w) =
    (trivializationAt ℝ (Bundle.Trivial M ℝ) x).linearMapAt ℝ y
      (g (L.symm (L v)) (L.symm (L w))) at he
  rw [L.symm_apply_apply,L.symm_apply_apply] at he
  simpa using he.symm

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1500000 in
theorem local_form (x : M) :
    ∃ U ∈ 𝓝 x, ∃ s : ∀ y, B y,
      ContMDiffOn I ((I).prod 𝓘(ℝ,Form E)) ∞
        (fun y => TotalSpace.mk' (Form E) (E := B) y (s y)) U ∧
      ∀ y ∈ U, Good (s y) := by
  let e := trivializationAt (Form E) B x
  let c : Form E := innerSL ℝ
  let s (y : M) : B y := e.symm (F := Form E) (E := B) y c
  have he (y : M) (hy : y ∈ e.baseSet) : (e ⟨y,s y⟩).2 = c :=
    congrArg Prod.snd (e.apply_mk_symm (F := Form E) (E := B) hy c)
  refine ⟨e.baseSet,e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x),
    s,?_,?_⟩
  · apply (e.contMDiffOn_section_baseSet_iff
      (F := Form E) (E := B) (IB := I) (n := ∞) (s := s)).mpr
    exact contMDiffOn_const.congr he
  · intro y hy
    exact good_of_coordinates x y hy.1 (he y hy)

end
end LedrappierYoung.SmoothMetric
