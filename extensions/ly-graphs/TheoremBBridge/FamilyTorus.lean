import TheoremBBridge.FamilyData

/-!
# Smooth toral automorphisms and Fourier forcing

An integral matrix acts on the pair of unit additive circles, with
composition given by matrix multiplication. Smoothness follows by
lifting each integral character locally to a real linear function.
For any expanding eigenline with normalized frequency, the phase
advance on a translation by parameter `t` is `t/2` modulo one.
-/

open Set Filter Topology Real Manifold
open scoped ContDiff Manifold
open InvariantGraphs.ExampleCat LedrappierYoung.CatModel

namespace LedrappierYoung.Fourier

noncomputable section

local notation "R" => 𝓘(ℝ,ℝ)
local notation "BaseI" => (ModelWithCorners.prod R R)

@[simp] theorem act_one (x : X) : act 1 x = x := by
  simp [act]

theorem act_mul (A B : ToralGL) (x : X) : act (A * B) x = act A (act B x) := by
  apply Prod.ext <;>
    simp only [act,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,
      add_smul,mul_smul,smul_add] <;> abel

private theorem smooth_multiple (n : ℤ) {p : X → UnitAddCircle} {x : X}
    (hp : ContMDiffAt BaseI R ∞ p x) :
    ContMDiffAt BaseI R ∞ (fun z => n • p z) x := by
  obtain ⟨u,hu,he⟩ := lift_at hp
  have hc : ContDiff ℝ ∞ (fun t : ℝ => (n : ℝ) * t) := contDiff_const.mul contDiff_id
  have h := (contMDiff_iff_contDiff.mpr hc _).comp x hu
  apply ((smooth_reduce _).comp x h).congr_of_eventuallyEq
  filter_upwards [he] with z hz
  change n • p z = reduce ((n : ℝ) * u z)
  rw [← zsmul_eq_mul, map_zsmul, hz]

theorem smooth_phase (k : Mode) : ContMDiff BaseI R ∞ (phase k) := by
  intro x
  have h₁ : ContMDiffAt BaseI R ∞ Prod.fst x := contMDiffAt_fst
  have h₂ : ContMDiffAt BaseI R ∞ Prod.snd x := contMDiffAt_snd
  exact plus (smooth_multiple (k 0) h₁) (smooth_multiple (k 1) h₂)

theorem smooth_act (A : ToralGL) : ContMDiff BaseI BaseI ∞ (act A) := by
  intro x
  exact (smooth_phase (A.val 0) x).prodMk (smooth_phase (A.val 1) x)

/-- The toral automorphism induced by the given integral matrix. -/
def base (A : ToralGL) : X ≃ₜ X where
  toFun := act A
  invFun := act A⁻¹
  left_inv x := by rw [← act_mul,inv_mul_cancel,act_one]
  right_inv x := by rw [← act_mul,mul_inv_cancel,act_one]
  continuous_toFun := (smooth_act A).continuous
  continuous_invFun := (smooth_act A⁻¹).continuous

@[simp] theorem base_apply (A : ToralGL) (x : X) : base A x = act A x := rfl

theorem base_symm (A : ToralGL) : (base A).symm = base A⁻¹ := by
  ext1 x
  rfl

theorem smooth_base (A : ToralGL) : ContMDiff BaseI BaseI ∞ (base A) := smooth_act A

theorem smooth_base_symm (A : ToralGL) : ContMDiff BaseI BaseI ∞ (base A).symm :=
  smooth_act A⁻¹

theorem smooth_forcing (k : Mode) : ContMDiff BaseI R ∞ (forcing k) := by
  intro x
  obtain ⟨u,hu,he⟩ := lift_at (smooth_phase k x)
  have hc : ContDiff ℝ ∞ (fun t : ℝ => cos (2 * π * t)) :=
    (contDiff_const.mul contDiff_id).cos
  apply ((contMDiff_iff_contDiff.mpr hc _).comp x hu).congr_of_eventuallyEq
  filter_upwards [he] with z hz
  change period.lift (phase k z) = cos (2 * π * u z)
  rw [← hz]
  rfl

theorem base_zero (A : ToralGL) : base A 0 = 0 := by simp [act]

theorem phase_orbit (k : Mode) (v : Vec) (t : ℝ) (x : X) :
    phase k (orbit v t x) = phase k x + ((frequency k v * t : ℝ) : UnitAddCircle) := by
  simp only [phase, orbit, smul_add]
  rw [add_add_add_comm,← AddCircle.coe_zsmul,← AddCircle.coe_zsmul,← AddCircle.coe_add]
  simp only [frequency, add_mul, mul_assoc, zsmul_eq_mul]

theorem base_orbit (d : Data) (t : ℝ) (x : X) :
    base d.A (orbit d.v t x) = orbit d.v (d.l*t) (base d.A x) := by
  have h (i : Fin 2) : phase (d.A.val i) (orbit d.v t x) =
      phase (d.A.val i) x + ((d.v i * (d.l*t) : ℝ) : UnitAddCircle) := by
    rw [phase_orbit,show frequency (d.A.val i) d.v = d.l * d.v i from d.eigen i,
      show d.l * d.v i * t = d.v i * (d.l*t) by ring]
  exact Prod.ext (h 0) (h 1)

theorem forcing_wave (d : Data) (t : ℝ) :
    forcing d.k (orbit d.v t 0) = cos (π*t) := by
  unfold forcing
  rw [phase_orbit,d.normal,show phase d.k 0 = 0 by simp [phase],
    show (1:ℝ)/2 * t = t/2 by ring]
  exact wave t

theorem forcing_lip (d : Data) (t : ℝ) (x : X) :
    |forcing d.k (orbit d.v t x) - forcing d.k x| ≤ π*|t| := by
  unfold forcing
  rw [phase_orbit,d.normal,show (1:ℝ)/2 * t = t/2 by ring]
  exact lip t (phase d.k x,0)

theorem forcing_bound (k : Mode) (x : X) : |forcing k x| ≤ 1 :=
  bound (phase k x,0)

end
end LedrappierYoung.Fourier
