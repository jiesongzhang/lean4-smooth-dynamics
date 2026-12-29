import TheoremBBridge.SlopeWindowBasis

/-!
# The hyperbolic block of a toral product

For determinant ±1 the hyperbolicity test is |tr| > 1 + det. This
covers both orientations and both signs of the trace. We locate a real
root strictly inside (-1,1) by the intermediate value theorem and prove
that the other root lies outside the closed unit interval.
-/

open Set

namespace LedrappierYoung.StrongArc.Cone

/-- The integer matrix with rows (a,b) and (c,d), acting in coordinates
0 and 2. Coordinate 1 will carry the identity. -/
structure HyperbolicBlock where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  unimodular : a*d - b*c = 1 ∨ a*d - b*c = -1
  hyperbolic : 1 + (a*d - b*c) < |a+d|

namespace HyperbolicBlock

variable (M : HyperbolicBlock)

theorem lower_ne_zero : M.c ≠ 0 := by
  intro hc
  have hd := M.unimodular
  have ht := M.hyperbolic
  rw [hc,mul_zero,sub_zero] at hd ht
  have hp : (1 + M.a*M.d)^2 < (M.a + M.d)^2 := by
    rw [← sq_abs (M.a + M.d)]
    exact pow_lt_pow_left₀ ht (by omega) (by decide)
  have hsq (a d : ℤ) (h : a*d = 1 ∨ a*d = -1) : 0 ≤ a^2 - 1 := by
    have ha : a ≠ 0 := by
      intro he
      rw [he,zero_mul] at h
      omega
    rcases (show a ≤ -1 ∨ 1 ≤ a by omega) with h' | h' <;> nlinarith
  have hu := hsq M.a M.d hd
  have hv := hsq M.d M.a (by rw [mul_comm]; exact hd)
  nlinarith only [hp,mul_nonneg hu hv]

private theorem pos_roots {T D : ℝ} (hd : -1 ≤ D) (ht : 1+D < T) :
    ∃ s u : ℝ, |s| < 1 ∧ 1 < |u| ∧ s^2-T*s+D = 0 ∧ u^2-T*u+D = 0 := by
  let p := fun x : ℝ => x^2-T*x+D
  have h : Continuous p := by unfold p; fun_prop
  have hm : 0 ∈ Ioo (p 1) (p (-1)) := by
    constructor <;> unfold p <;> linarith
  obtain ⟨s,hs,he⟩ := intermediate_value_Ioo' (by norm_num : (-1:ℝ) ≤ 1) h.continuousOn hm
  change s^2-T*s+D = 0 at he
  have hu : 1 < T-s := by
    by_contra! hn
    nlinarith only [he,ht,mul_nonneg (sub_nonneg.mpr hs.2.le) (sub_nonneg.mpr hn)]
  exact ⟨s,T-s,abs_lt.mpr hs,hu.trans_le (le_abs_self _),he,by nlinarith only [he]⟩

/-- Both signs of the trace are allowed. -/
theorem roots :
    ∃ s u : ℝ, |s| < 1 ∧ 1 < |u| ∧
      s^2 - (M.a+M.d : ℝ)*s + (M.a*M.d - M.b*M.c : ℝ) = 0 ∧
      u^2 - (M.a+M.d : ℝ)*u + (M.a*M.d - M.b*M.c : ℝ) = 0 := by
  let T := (M.a+M.d : ℝ)
  let D := (M.a*M.d - M.b*M.c : ℝ)
  have hd : -1 ≤ D := by
    have hu : -1 ≤ M.a*M.d - M.b*M.c := by
      rcases M.unimodular with h | h <;> omega
    unfold D
    exact_mod_cast hu
  have ht : 1 + D < |T| := by
    unfold T D
    exact_mod_cast M.hyperbolic
  rcases lt_or_ge T 0 with h | h
  · rw [abs_of_neg h] at ht
    obtain ⟨s,u,hs,hu,he,hf⟩ := pos_roots hd ht
    refine ⟨-s,-u,by rwa [abs_neg],by rwa [abs_neg],?_,?_⟩
    · change (-s)^2 - T*(-s) + D = 0
      nlinarith only [he]
    · change (-u)^2 - T*(-u) + D = 0
      nlinarith only [hf]
  rw [abs_of_nonneg h] at ht
  exact pos_roots hd ht

end HyperbolicBlock
end LedrappierYoung.StrongArc.Cone
