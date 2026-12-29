import TheoremBBridge.CUTorusHausdorff
import TheoremBBridge.CUBlockSpectrum

/-!
# Identification with the product of the two-torus and the circle

The middle coordinate is the circle fiber. Taking the first and last
coordinates together gives a measure-preserving topological group
isomorphism. It conjugates the unperturbed model to the specified
integer automorphism times the identity.
-/

open MeasureTheory Set

namespace LedrappierYoung.StrongArc.Cone.FlatTorus

noncomputable section

abbrev TwoTorus := UnitAddCircle × UnitAddCircle

local notation "T" => Fin 3 → UnitAddCircle

def split : Space ≃ₜ+ (TwoTorus × UnitAddCircle) where
  toFun x := (((x : T) 0,(x : T) 2),(x : T) 1)
  invFun y := ![y.1.1,y.2,y.1.2]
  left_inv x := by
    apply funext
    intro i
    fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  continuous_toFun := ((continuous_apply 0).prodMk (continuous_apply 2)).prodMk
    (continuous_apply 1)
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst.fst
    · exact continuous_snd
    · exact continuous_fst.snd

theorem split_preserves : MeasurePreserving split lebesgue volume := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure (TwoTorus × UnitAddCircle)) :=
    Measure.prod.instIsAddHaarMeasure ((volume : Measure UnitAddCircle).prod
      (volume : Measure UnitAddCircle)) (volume : Measure UnitAddCircle)
  apply AddMonoidHom.measurePreserving (f := split.toAddEquiv.toAddMonoidHom)
    split.continuous split.surjective
  rw [measure_univ (μ := lebesgue)]
  change 1 = (((volume : Measure UnitAddCircle).prod volume).prod
    (volume : Measure UnitAddCircle)) univ
  rw [← univ_prod_univ,Measure.prod_prod,← univ_prod_univ,Measure.prod_prod,
    UnitAddCircle.measure_univ,one_mul,one_mul]

theorem split_hausdorff : MeasurePreserving split
    ((μH[(3:ℝ)] (univ : Set Space))⁻¹ • (μH[(3:ℝ)] : Measure Space)) volume := by
  rw [normalized_hausdorff]
  exact split_preserves

def blockHom (A : HyperbolicBlock) : TwoTorus →+ TwoTorus where
  toFun y := (A.a • y.1 + A.b • y.2,A.c • y.1 + A.d • y.2)
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,smul_add] <;> abel

theorem split_product (A : HyperbolicBlock) (x : Space) :
    split (product A x) = (blockHom A (split x).1,(split x).2) := by
  obtain ⟨h₀,h₁,h₂⟩ := product_coordinates A x
  exact Prod.ext (Prod.ext h₀ h₂) h₁

/-- The matrix entries in the usual base and circle coordinates. -/
theorem split_GL (A : Matrix.GeneralLinearGroup (Fin 2) ℤ) (hA : HyperbolicBlock.Spectral A)
    (x : Space) :
    split (product (HyperbolicBlock.ofGL A hA) x) =
      ((A.val 0 0 • (split x).1.1 + A.val 0 1 • (split x).1.2,
        A.val 1 0 • (split x).1.1 + A.val 1 1 • (split x).1.2),(split x).2) :=
  split_product _ _

theorem block_bijective (A : HyperbolicBlock) : Function.Bijective (blockHom A) := by
  constructor
  · intro y z h
    have hr : split (product A (split.symm (y,0))) =
        split (product A (split.symm (z,0))) := by
      rw [split_product,split_product,split.apply_symm_apply,split.apply_symm_apply]
      exact Prod.ext h rfl
    have he := split.symm.injective ((product A).injective (split.injective hr))
    exact congrArg Prod.fst he
  intro y
  obtain ⟨x,hx⟩ := (product A).surjective (split.symm (y,0))
  refine ⟨(split x).1,?_⟩
  have he := split_product A x
  change product A x = split.symm (y,0) at hx
  rw [hx,split.apply_symm_apply] at he
  exact congrArg Prod.fst he.symm

/-- The base automorphism in ordinary torus coordinates. -/
def blockMap (A : HyperbolicBlock) : TwoTorus ≃ₜ+ TwoTorus := by
  let e := AddEquiv.ofBijective (blockHom A) (block_bijective A)
  have hc : Continuous e := by
    change Continuous (fun y : TwoTorus => (A.a • y.1 + A.b • y.2,A.c • y.1 + A.d • y.2))
    fun_prop
  exact { e with
    continuous_toFun := hc
    continuous_invFun := (Continuous.homeoOfEquivCompactToT2 hc).symm.continuous }

theorem conjugates_product (A : HyperbolicBlock) :
    Function.Semiconj split (product A) (Prod.map (blockMap A) id) :=
  split_product A

end
end LedrappierYoung.StrongArc.Cone.FlatTorus
