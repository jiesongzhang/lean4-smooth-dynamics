module

public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The toral base and cosine forcing of the two-rate example

The symmetric integer matrix with rows (2,1) and (1,1) has expanding
eigenvalue (3 + √5)/2. We normalize its expanding direction by requiring
the cosine forcing along the line through the origin to equal cos(πt).
Every such line is dense, since returning the first coordinate to its
initial value rotates the second circle by the irrational slope.
-/

@[expose] public section

open Set Real

namespace InvariantGraphs.ExampleCat

noncomputable section

abbrev X := UnitAddCircle × UnitAddCircle

def lam : ℝ := (3 + √5) / 2

theorem one_lt_lam : 1 < lam := by
  unfold lam
  linarith [sqrt_nonneg 5]

theorem lam_relation : lam * (lam - 2) = 1 + (lam - 2) := by
  unfold lam
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem slope_irrational : Irrational (lam - 2) := by
  have h : Irrational (√5) := by simpa using (by decide : Nat.Prime 5).irrational_sqrt
  simpa [lam] using ((h.natCast_add 3).div_natCast (by decide : (2:ℕ) ≠ 0)).sub_natCast 2

/-- The hyperbolic toral automorphism. -/
def T : X ≃ X where
  toFun x := (x.1 + x.1 + x.2, x.1 + x.2)
  invFun y := (y.1 - y.2, y.2 + y.2 - y.1)
  left_inv x := by ext <;> dsimp <;> abel
  right_inv y := by ext <;> dsimp <;> abel

theorem continuous_T : Continuous T := by
  change Continuous (fun x : X => (x.1 + x.1 + x.2, x.1 + x.2))
  fun_prop

theorem continuous_T_symm : Continuous T.symm := by
  change Continuous (fun y : X => (y.1 - y.2, y.2 + y.2 - y.1))
  fun_prop

@[simp] theorem T_zero : T 0 = 0 := by
  change ((0 : UnitAddCircle) + 0 + 0, (0 : UnitAddCircle) + 0) = 0
  simp

/-- Translation by t on an expanding eigenline. -/
def E (t : ℝ) (x : X) : X :=
  (x.1 + ((t / 2 : ℝ) : UnitAddCircle),
   x.2 + (((lam - 2) * t / 2 : ℝ) : UnitAddCircle))

theorem continuous_E (t : ℝ) : Continuous (E t) :=
  (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)

theorem continuous_orbit (x : X) : Continuous (fun t => E t x) := by
  have h : Continuous (fun t : ℝ => (t : UnitAddCircle)) := AddCircle.continuous_mk' 1
  exact (continuous_const.add (h.comp (continuous_id.div_const 2))).prodMk
    (continuous_const.add (h.comp ((continuous_const.mul continuous_id).div_const 2)))

@[simp] theorem E_zero (x : X) : E 0 x = x := by
  simp [E]

theorem E_add (t s : ℝ) (x : X) : E t (E s x) = E (t+s) x := by
  apply Prod.ext <;> simp only [E, add_assoc, ← AddCircle.coe_add] <;> congr 2 <;> ring

theorem T_E (t : ℝ) (x : X) : T (E t x) = E (lam*t) (T x) := by
  have hu : (lam * t) / 2 = t / 2 + t / 2 + (lam - 2) * t / 2 := by ring
  have hv : (lam - 2) * (lam * t) / 2 = t / 2 + (lam - 2) * t / 2 := by
    rw [show (lam - 2) * (lam * t) = lam * (lam - 2) * t by ring, lam_relation]
    ring
  apply Prod.ext
  · change (E t x).1 + (E t x).1 + (E t x).2 =
      x.1 + x.1 + x.2 + (((lam * t) / 2 : ℝ) : UnitAddCircle)
    rw [hu, AddCircle.coe_add, AddCircle.coe_add]
    simp only [E]
    abel
  · change (E t x).1 + (E t x).2 =
      x.1 + x.2 + (((lam - 2) * (lam * t) / 2 : ℝ) : UnitAddCircle)
    rw [hv, AddCircle.coe_add]
    simp only [E]
    abel

theorem E_return (n : ℤ) (x : X) :
    E (2 * n) x = (x.1, x.2 + n • ((lam - 2 : ℝ) : UnitAddCircle)) := by
  have hn : ((n : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨n, by rw [zsmul_eq_mul, mul_one]⟩
  have hs : (lam - 2) * (2 * n) / 2 = n • (lam - 2) := by
    rw [zsmul_eq_mul]
    ring
  simp only [E, show 2 * (n : ℝ) / 2 = n by ring, hn, add_zero, hs, AddCircle.coe_zsmul]

theorem dense_orbit (x : X) : DenseRange (fun t => E t x) := by
  have hd : DenseRange (fun n : ℤ => n • ((lam - 2 : ℝ) : UnitAddCircle)) :=
    (AddCircle.denseRange_zsmul_coe_iff (a := lam - 2) (p := (1:ℝ))).mpr
      (by simpa using slope_irrational)
  intro y
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (y.1 - x.1)
  change (v : UnitAddCircle) = y.1 - x.1 at hv
  let z := E (2 * v) x
  have hz : z.1 = y.1 := by
    change x.1 + ((2 * v / 2 : ℝ) : UnitAddCircle) = y.1
    rw [show 2 * v / 2 = v by ring, hv, add_sub_cancel]
  let g : UnitAddCircle → X := fun w => (z.1, z.2 + w)
  have hg : Continuous g := continuous_const.prodMk (continuous_const.add continuous_id)
  have heq : g (y.2 - z.2) = y := by
    simp [g, hz, add_sub_cancel]
  have hmem := mem_closure_image hg.continuousAt (hd (y.2 - z.2))
  rw [heq] at hmem
  refine closure_mono ?_ hmem
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact ⟨2 * n + 2 * v, (E_add _ _ _).symm.trans (E_return n z)⟩

theorem period : Function.Periodic (fun u : ℝ => cos (2 * π * u)) 1 := by
  intro u
  simp only [mul_add, mul_one, cos_add_two_pi]

/-- A globally defined real function on the torus. -/
def ψ (x : X) : ℝ := period.lift x.1

theorem continuous_ψ : Continuous ψ := by
  have h : Continuous period.lift := by
    rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff]
    change Continuous (fun t : ℝ => cos (2 * π * t))
    fun_prop
  exact h.comp continuous_fst

theorem bound (x : X) : |ψ x| ≤ 1 := by
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective x.1
  unfold ψ
  rw [← hu]
  exact abs_cos_le_one _

theorem wave (t : ℝ) : ψ (E t 0) = cos (π * t) := by
  change period.lift (0 + ((t/2 : ℝ) : UnitAddCircle)) = _
  rw [zero_add]
  change cos (2 * π * (t/2)) = cos (π * t)
  ring_nf

theorem lip (t : ℝ) (x : X) : |ψ (E t x) - ψ x| ≤ π * |t| := by
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective x.1
  change (u : UnitAddCircle) = x.1 at hu
  change |period.lift (x.1 + ((t/2 : ℝ) : UnitAddCircle)) - period.lift x.1| ≤ _
  rw [← hu, ← AddCircle.coe_add]
  change |cos (2 * π * (u + t/2)) - cos (2 * π * u)| ≤ _
  refine (abs_cos_sub_cos_le _ _).trans_eq ?_
  rw [show 2 * π * (u + t / 2) - 2 * π * u = π * t by ring, abs_mul, abs_of_pos pi_pos]

end
end InvariantGraphs.ExampleCat
