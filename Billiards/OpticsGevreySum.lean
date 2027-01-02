module

public import Billiards.OpticsGevreyWeight
public import Billiards.DiskPatches

@[expose] public section

/-!
# Compensation for narrow beams at the deeper collision count

At level l use 2(M + 2^(l²)) circular impacts. Disjointness is needed
only to transfer the sharper estimates to the derivative of the sum.
The ordinary smooth-series bounds justify termwise differentiation.
-/

noncomputable section

open scoped ContDiff

namespace Billiards.Optics.Gevrey

open Coding

theorem depth_ge (l : ℕ) : l^2 ≤ depth l := (Nat.lt_two_pow_self).le

theorem loss {r : ℝ} (hr : 0 < r) {l : ℕ} (hl : 1/(2:ℝ)^l ≤ r)
    {p : ℕ} (hp : 1 ≤ p) (j M : ℕ) :
    (r^j)⁻¹ / 2^(2*(M+depth l)) ≤ gain p ^ j * (j.factorial:ℝ) ^ (p:ℝ)⁻¹ := by
  have hu : r⁻¹ ≤ 2^l := by
    rw [inv_eq_one_div,div_le_iff₀ hr,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hl
  have ht : (r^j)⁻¹ ≤ 2^(j*l) := by
    rw [← inv_pow,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hu j
  refine (div_le_div_of_nonneg_right ht
    (by positivity : 0 ≤ (2:ℝ)^(2*(M+depth l)))).trans ?_
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : depth l ≤ 2*(M+depth l)))).trans
    (saving hp j l)

theorem improved {r : ℝ} (hr : 0 < r) {l : ℕ} (hl : 1/(2:ℝ)^l ≤ r)
    {p : ℕ} (hp : 1 ≤ p) (j M : ℕ) {C s : ℝ} (hC : 1 ≤ C) :
    weight C s j * r * (r^j)⁻¹ / 2^(2*(M+depth l)) ≤
      weight (C*gain p) (s+(p:ℝ)⁻¹) j * r := by
  have hm := loss hr hl hp j M
  have he := pow_le_pow_right₀ (gain_ge p) (by omega : j ≤ j+1)
  have hf := mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ (j.factorial:ℝ) ^ (p:ℝ)⁻¹)
  rw [mul_div_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (hm.trans hf)
    (mul_nonneg (weight_nonneg (zero_le_one.trans hC) s j) hr.le)) ?_
  unfold weight
  rw [mul_pow C,Real.rpow_add (by positivity : 0 < (j.factorial:ℝ))]
  exact le_of_eq (by ring)

variable {ι : Type} {B : ι → Beam} {f : ι → ℝ → ℝ} {lo hi : ℝ} {M : ℕ} {l : ι → ℕ}

structure Profiles (B : ι → Beam) (f : ι → ℝ → ℝ) (lo hi : ℝ)
    (M : ℕ) (l : ι → ℕ) : Prop where
  place : Gluing.Placement B lo hi l
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  support : ∀ i x, x ∉ (B i).enlarged → f i x = 0
  estimates : ∀ s : ℝ, 1 < s → ∃ C : ℝ, 1 ≤ C ∧ ∀ i j x,
    ‖iteratedDeriv j (f i) x‖ ≤
      weight C s j * (B i).width * ((B i).width^j)⁻¹ / 2^(2*(M+depth (l i)))

namespace Profiles

variable (h : Profiles B f lo hi M l)
include h

theorem side : ∃ C : ℝ, 1 ≤ C ∧ Gluing.Side B f lo hi M (weight C 2) l := by
  obtain ⟨C,hC,hb⟩ := h.estimates 2 (by norm_num)
  refine ⟨C,hC,h.place.sep,h.place.bounds,h.place.left,h.place.right,h.place.small,
    weight_nonneg (zero_le_one.trans hC) 2,h.smooth,h.support,?_⟩
  intro j i x
  have hc := weight_nonneg (zero_le_one.trans hC) 2 j
  have hp := (B i).pos
  have hd := depth_ge (l i)
  exact (hb i j x).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega : 2*(M+(l i)^2) ≤ 2*(M+depth (l i)))))

theorem all_orders (hsize : hi-lo ≤ 1) : AllOrders (Gluing.correction f) := by
  obtain ⟨_,_,S⟩ := h.side
  refine ⟨S.smooth_sum,?_⟩
  intro s hs
  obtain ⟨p,hp,hq⟩ := inverse_small (by linarith : 0 < s - (s+1)/2)
  obtain ⟨C,hC,hb⟩ := h.estimates ((s+1)/2) (by linarith)
  have hD := one_le_mul_of_one_le_of_one_le hC (gain_ge p)
  have hd := zero_le_one.trans hD
  refine ⟨C*gain p,hD,?_⟩
  intro j x
  by_cases hu : ∃ i, x ∈ (B i).enlarged
  · obtain ⟨i,hi'⟩ := hu
    rw [S.single_norm j i hi']
    have hw : (B i).width ≤ 1 := by linarith [S.left i,S.right i]
    refine ((hb i j x).trans (improved (B i).pos (S.small i) hp j M hC)).trans ?_
    exact (mul_le_of_le_one_right (weight_nonneg hd _ _) hw).trans
      (weight_mono hd le_rfl (by linarith) j)
  · push Not at hu
    rw [S.flat j hu,norm_zero]
    exact weight_nonneg hd _ _

end Profiles
end Billiards.Optics.Gevrey
