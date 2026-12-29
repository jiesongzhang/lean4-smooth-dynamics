import TheoremBBridge.SlopeWindowCone

/-!
# Bounds and uniqueness of invariant lines inside a cone

The largest deviation from the reference axis is tested on a compact
base. For two candidate graphs in the same cone the error scales
with their distance, forcing equality.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace LedrappierYoung.StrongArc.Cone

variable {X : Type} {f : X ≃ X} {r : Fin 3 → ℝ} {δ γ : ℝ}
variable [TopologicalSpace X] {D : X → Coeff →L[ℝ] Coeff}
    {i j : Fin 3} {p q : X → Coeff}

theorem Line.le (P : Line f D j p) (x : X) (i : Fin 3) : |p x i| ≤ 1 :=
  (coeff_le _ _).trans_eq (P.norm x)

theorem Narrow.pivot (H : Narrow D r δ γ) (P : Line f D j p) (x : X) :
    |r j - D x (p x) j| ≤ δ := by
  have h := H.rows x (p x) j
  rwa [P.norm,P.axis, mul_one, mul_one,abs_sub_comm] at h

theorem Narrow.line_error (H : Narrow D r δ γ) (P : Line f D j p) (x : X) (i : Fin 3) :
    |r j * p (f x) i - r i * p x i| ≤ 2 * δ := by
  have h := H.rows x (p x) i
  rw [P.norm,mul_one] at h
  rw [two_mul]
  refine (abs_sub_le _ (D x (p x) i) _).trans (add_le_add ?_ h)
  have he : D x (p x) i = D x (p x) j * p (f x) i := congrFun (P.eq x) i
  rw [he, ← sub_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_left (P.le _ _) (abs_nonneg _)).trans
    ((mul_one _).trans_le (H.pivot P x))

private theorem three_errors {a b c k : ℝ}
    (ha : |a| ≤ k) (hb : |b| ≤ k) (hc : |c| ≤ k) :
    |a - b + c| ≤ 3 * k := by
  linarith [(abs_add_le (a-b) c).trans (add_le_add (abs_sub _ _) le_rfl)]

theorem Narrow.diff_error (H : Narrow D r δ γ) (P : Line f D j p) (Q : Line f D j q)
    (x : X) (i : Fin 3) {K : ℝ} (hk : ∀ y, ‖p y - q y‖ ≤ K) :
    |r j * (p (f x) i - q (f x) i) - r i * (p x i - q x i)| ≤ 3 * (δ*K) := by
  have ha : |(r j - D x (p x) j) * (p (f x) i - q (f x) i)| ≤ δ*K := by
    rw [abs_mul]
    exact mul_le_mul (H.pivot P x) ((coeff_le (p (f x) - q (f x)) i).trans (hk _))
      (abs_nonneg _) H.error.le
  have hb (l) : |(D x (p x) l - D x (q x) l) - r l * (p x l - q x l)| ≤ δ*K := by
    have h := H.rows x (p x - q x) l
    rw [map_sub, Pi.sub_apply, Pi.sub_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hk _) H.error.le)
  have hc : |(D x (p x) j - D x (q x) j) * q (f x) i| ≤ δ*K := by
    have h := hb j
    rw [P.axis,Q.axis,sub_self,mul_zero,sub_zero] at h
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (Q.le _ _) (abs_nonneg _)).trans ((mul_one _).trans_le h)
  have hp : D x (p x) i = D x (p x) j * p (f x) i := congrFun (P.eq x) i
  have hq : D x (q x) i = D x (q x) j * q (f x) i := congrFun (Q.eq x) i
  refine le_trans (le_of_eq (congrArg abs ?_)) (three_errors ha hc (hb i))
  rw [hp,hq]
  ring

variable [CompactSpace X]

theorem Narrow.near (H : Narrow D r δ γ) (P : Line f D j p) (x : X) :
    ‖p x - Pi.single j 1‖ ≤ 2 * δ / γ := by
  have hb := div_nonneg (mul_nonneg zero_le_two H.error.le) H.pos.le
  refine (pi_norm_le_iff_of_nonneg hb).mpr fun i => ?_
  by_cases hi : i = j
  · simpa [hi,P.axis] using hb
  rw [Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero, Real.norm_eq_abs,le_div_iff₀' H.pos]
  exact H.max_bound (f := f) hi ((continuous_apply i).comp P.cont)
    (fun y => H.line_error P y i) x

theorem Narrow.unique (H : Narrow D r δ γ) (P : Line f D j p) (Q : Line f D j q) : p = q := by
  funext x
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn ⟨x,mem_univ _⟩
    (P.cont.sub Q.cont).norm.continuousOn
  let K := ‖p y - q y‖
  have hk (z : X) : ‖p z - q z‖ ≤ K := hy (mem_univ z)
  by_contra h
  have hp : 0 < K := (norm_pos_iff.mpr (sub_ne_zero.mpr h)).trans_le (hk x)
  have hb := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
    (mul_nonneg H.error.le hp.le)) H.pos.le
  have ht : ‖p y - q y‖ ≤ 3 * (δ*K) / γ := by
    refine (pi_norm_le_iff_of_nonneg hb).mpr fun i => ?_
    by_cases hi : i = j
    · simpa [hi,P.axis,Q.axis] using hb
    rw [Pi.sub_apply,Real.norm_eq_abs,le_div_iff₀' H.pos]
    exact H.max_bound (u := fun z => p z i - q z i) (f := f) hi
      (((continuous_apply i).comp P.cont).sub ((continuous_apply i).comp Q.cont))
      (fun z => H.diff_error P Q z i hk) y
  have hf := (le_div_iff₀' H.pos).mp ht
  rw [← mul_assoc] at hf
  exact (mul_lt_mul_of_pos_right H.small hp).not_ge hf

end LedrappierYoung.StrongArc.Cone
