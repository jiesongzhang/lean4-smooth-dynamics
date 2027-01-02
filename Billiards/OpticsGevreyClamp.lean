module

public import Billiards.OpticsGevreyTransition
public import Billiards.ExtendWall

/-! # A Gevrey cutoff and the saturation of an optical graph -/

@[expose] public section
noncomputable section
namespace Billiards.Optics.Gevrey.Seal
open Real Set Rounding
open scoped ContDiff InnerProductSpace


variable (J : Collar)

def gate (x : ℝ) := transition ((x+J.b)/(J.b-J.a)) * transition ((J.b-x)/(J.b-J.a))

theorem gate_range (x : ℝ) : 0 ≤ gate J x ∧ gate J x ≤ 1 := by
  unfold gate
  exact ⟨mul_nonneg (transition_range _).1 (transition_range _).1,
    (mul_le_of_le_one_left (transition_range _).1 (transition_range _).2).trans
      (transition_range _).2⟩

theorem gate_one {x : ℝ} (hx : |x| ≤ J.a) : gate J x = 1 := by
  have hh := sub_pos.mpr J.gap
  have ha : 1 ≤ (x+J.b)/(J.b-J.a) :=
    (le_div_iff₀ hh).mpr (by linarith [abs_le.mp hx])
  have hb : 1 ≤ (J.b-x)/(J.b-J.a) :=
    (le_div_iff₀ hh).mpr (by linarith [abs_le.mp hx])
  rw [gate,transition_right ha,transition_right hb,one_mul]

theorem gate_zero {x : ℝ} (hx : J.b ≤ |x|) : gate J x = 0 := by
  have hh := sub_pos.mpr J.gap
  rcases le_abs.mp hx with h|h
  · have hb : (J.b-x)/(J.b-J.a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
    rw [gate,transition_left hb,mul_zero]
  · have ha : (x+J.b)/(J.b-J.a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
    rw [gate,transition_left ha,zero_mul]

theorem gate_all : AllOrders (gate J) := by
  have h₁ := transition_all.affine (J.b-J.a)⁻¹ (J.b/(J.b-J.a))
  have h₂ := transition_all.affine (-(J.b-J.a)⁻¹) (J.b/(J.b-J.a))
  convert h₁.mul h₂ using 1
  funext x
  simp only [gate,Pi.mul_apply]
  congr 2 <;> ring

def clamp := primitive (gate J)
theorem clamp_smooth : ContDiff ℝ ∞ (clamp J) := primitive_smooth (gate_all J).smooth
theorem clamp_deriv (x : ℝ) : HasDerivAt (clamp J) (gate J x) x :=
  primitive_deriv (gate_all J).smooth.continuous _

theorem dist_bound (x y : ℝ) (h : x ≤ y) : clamp J y - clamp J x ∈ Icc 0 (y-x) := by
  rcases h.eq_or_lt with rfl|h
  · simp
  obtain ⟨u,_,he⟩ := variation (clamp_deriv J) h
  rw [he]
  exact ⟨mul_nonneg (gate_range J _).1 (sub_nonneg.mpr h.le),
    mul_le_of_le_one_left (sub_nonneg.mpr h.le) (gate_range J _).2⟩

@[simp] theorem clamp_zero : clamp J 0 = 0 := primitive_zero _

theorem abs_clamp (x : ℝ) : |clamp J x| ≤ |x| ∧ |x-clamp J x| ≤ |x| := by
  rcases le_total 0 x with h|h
  · have hh := dist_bound J _ _ h
    rw [clamp_zero,sub_zero,sub_zero,mem_Icc] at hh
    rw [abs_of_nonneg h,abs_of_nonneg hh.1,abs_of_nonneg (sub_nonneg.mpr hh.2)]
    exact ⟨hh.2,sub_le_self _ hh.1⟩
  · have hh := dist_bound J _ _ h
    rw [clamp_zero,mem_Icc] at hh
    rw [abs_of_nonpos h,abs_of_nonpos (by linarith [hh.1] : clamp J x ≤ 0),
      abs_of_nonpos (by linarith [hh.2] : x-clamp J x ≤ 0)]
    constructor <;> linarith [hh.1,hh.2]

theorem clamp_range (x : ℝ) : |clamp J x| ≤ J.b := by
  have hb := J.positive.trans J.gap
  rcases le_or_gt |x| J.b with h|h
  · exact (abs_clamp J x).1.trans h
  rw [lt_abs] at h
  rcases h with h|h
  · obtain ⟨u,hu,he⟩ := variation (clamp_deriv J) h
    have hz : gate J u = 0 := gate_zero J (by
      rw [abs_of_pos (hb.trans hu.1)]
      exact hu.1.le)
    rw [hz,zero_mul,sub_eq_zero] at he
    rw [he]
    exact (abs_clamp J _).1.trans_eq (abs_of_pos hb)
  · obtain ⟨u,hu,he⟩ := variation (clamp_deriv J) (show x < -J.b by linarith)
    have hz : gate J u = 0 := gate_zero J (by
      rw [abs_of_neg (lt_trans hu.2 (neg_neg_of_pos hb))]
      change J.b ≤ -u
      linarith [hu.2])
    rw [hz,zero_mul,sub_eq_zero] at he
    rw [← he]
    exact (abs_clamp J _).1.trans_eq (by rw [abs_neg,abs_of_pos hb])

theorem exact_clamp {x : ℝ} (hx : |x| ≤ J.a) : clamp J x = x := by
  have on (u : ℝ) (hu : |u| ≤ J.a) : gate J u = 1 :=
    gate_one J hu
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  rcases lt_trichotomy 0 x with h|h|h
  · obtain ⟨u,hu,he⟩ := variation (clamp_deriv J) h
    rw [on u (abs_le.mpr (by constructor <;> linarith [hu.1,hu.2,J.positive])),
      clamp_zero] at he
    linarith
  · rw [← h,clamp_zero]
  · obtain ⟨u,hu,he⟩ := variation (clamp_deriv J) h
    rw [on u (abs_le.mpr (by constructor <;> linarith [hu.1,hu.2,J.positive])),
      clamp_zero] at he
    linarith

end Billiards.Optics.Gevrey.Seal
