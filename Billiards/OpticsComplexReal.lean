module

public import Billiards.OpticsComplexPicard

@[expose] public section

/-!
# Agreement on the real diameter of the complex Picard disk

Here the comparison takes place in the complex space. Thus it does
not presuppose that an analytically constructed pair takes real values.
We prove this fact by comparing with a real solution of the physical ODE.
-/

noncomputable section

open Set Filter Topology

namespace Billiards.Optics.CRow

theorem disk_real {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2) : (t:ℂ) ∈ disk := by
  rw [disk_iff, Complex.norm_real, Real.norm_eq_abs]
  exact abs_lt.mpr ht

theorem real_deriv {p : ℂ → Point} {u : Point} {t : ℝ}
    (h : HasDerivAt p u (t:ℂ)) : HasDerivAt (fun x : ℝ => p x) u t := by
  have h₁ : HasDerivAt (fun z => (p z).1) u.1 (t:ℂ) :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt _ h
  have h₂ : HasDerivAt (fun z => (p z).2) u.2 (t:ℂ) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt _ h
  exact h₁.comp_ofReal.prodMk h₂.comp_ofReal

theorem embed_deriv {p : ℝ → Pair} {u : Pair} {t : ℝ}
    (h : HasDerivAt p u t) : HasDerivAt (fun x => embed (p x)) (embed u) t := by
  have h₁ : HasDerivAt (fun z => (p z).1) u.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ h
  have h₂ : HasDerivAt (fun z => (p z).2) u.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ h
  exact h₁.ofReal_comp.prodMk h₂.ofReal_comp

theorem agrees {F : ℂ → Point → Point} {x₀ : Point} {R : ℝ}
    (H : DiskPicard F x₀ R) {p : ℂ → Point} {q : ℝ → Point}
    (hp : DiskCurve x₀ R p)
    (hP : ∀ z ∈ disk, HasDerivAt p (F z (p z)) z)
    (hq : q 0 = x₀)
    (hb : ∀ t ∈ Ioo (-2:ℝ) 2, ‖q t-x₀‖ ≤ R)
    (hQ : ∀ t ∈ Ioo (-2:ℝ) 2, HasDerivAt q (F t (q t)) t) :
    ∀ t ∈ Ioo (-2:ℝ) 2, p t = q t := by
  have hR := H.nonneg
  have hz : (0:ℝ) ∈ Ioo (-2:ℝ) 2 := by constructor <;> norm_num
  have h (n : ℕ) : ∀ t ∈ Ioo (-2:ℝ) 2, ‖p t - q t‖ ≤ R * err n := by
    induction n with
    | zero =>
      intro t ht
      have hr := hp.range _ (disk_real ht)
      have hl := hb _ ht
      rw [norm_sub_rev] at hl
      rw [err,pow_zero,mul_one]
      linarith [norm_sub_le_norm_sub_add_norm_sub (p t) x₀ (q t)]
    | succ n ih =>
      intro t ht
      have hd (u : ℝ) (hu : u ∈ Ioo (-2:ℝ) 2) :
          HasDerivAt (fun x : ℝ => p x - q x) (F u (p u)-F u (q u)) u :=
        (real_deriv (hP _ (disk_real hu))).sub (hQ _ hu)
      have hdiff (u : ℝ) (hu : u ∈ Ioo (-2:ℝ) 2) :
          ‖F u (p u)-F u (q u)‖ ≤ R * err n / 4 :=
        (H.lip _ (disk_real hu) _ _ (hp.range _ (disk_real hu)) (hb _ hu)).trans
          (by linarith [ih u hu])
      have hm := (convex_Ioo (-2:ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu => (hd u hu).hasDerivWithinAt) hdiff hz ht
      rw [Complex.ofReal_zero,hp.init,hq,sub_self,sub_zero,sub_zero,Real.norm_eq_abs] at hm
      rw [err_next]
      linarith [mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le
        (show 0 ≤ R*err n/4 by unfold err; positivity)]
  intro t ht
  have hc : Tendsto (fun _ : ℕ => R) atTop (𝓝 R) := tendsto_const_nhds
  have he : ‖p t-q t‖ ≤ R * 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hc.mul err_tendsto) (fun n => h n t ht)
  rw [mul_zero] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))

variable {v : Window} {ε L : ℝ} {F : Pair → Pair → Pair}
    (H : Scope ε L) (hv : Fits v ε L)

include H hv in
theorem Fits.real_bound {α : ℝ → Pair} (hα : v.Solution F α) (hf : Controlled F)
    {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2) :
    ‖embed (α t) - embed v.x₀‖ ≤ ε/16 := by
  have hw : ‖v.b‖ ≤ ε/32 := by
    have hl : ‖v.b‖ ≤ v.b.1 + v.b.2 := by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos hv.left, abs_of_pos hv.right]
      exact max_le (by linarith [hv.right]) (by linarith [hv.left])
    have hh : 0 ≤ v.b.1+v.b.2 := by linarith [hv.left,hv.right]
    exact hl.trans ((le_mul_of_one_le_left hh H.one_le).trans hv.width)
  have hb (u : ℝ) (_ : u ∈ Ioo (-2:ℝ) 2) :
      ‖v.rhs F u (α u)‖ ≤ ‖v.b‖ :=
    (norm_mul_le v.b (F (α u) (v.height u))).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hf.bound _ _))
  have hm := (convex_Ioo (-2:ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hα.ode u hu).hasDerivWithinAt) hb
    (show (0:ℝ) ∈ Ioo (-2:ℝ) 2 by constructor <;> norm_num) ht
  rw [hα.initial,sub_zero, Real.norm_eq_abs] at hm
  rw [← embed_sub,embed_norm]
  linarith [mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le (norm_nonneg v.b)]

include H hv in
theorem Fits.compare {ρ : ℝ} (hr : |ρ| < ε) (s : Scheme)
    (hf : Controlled F)
    (he : ∀ x y : Pair, box x y → ‖x-centers‖ < ε → ‖y‖ < ε →
      s.field (ρ:ℂ) (embed x) (embed y) = embed (F x y))
    {α : ℝ → Pair} (hα : v.Solution F α)
    {p : ℂ → Point} (hp : DiskCurve (embed v.x₀) (ε/16) p)
    (hP : ∀ z ∈ disk, HasDerivAt p (scaleField (s.ode (ρ:ℂ) v) v.b.1 v.b.2 z (p z)) z) :
    ∀ t ∈ Ioo (-2:ℝ) 2, p t = embed (α t) := by
  have hr' : ‖(ρ:ℂ)‖ < ε := by simpa using hr
  apply agrees (hv.picard H s hr') hp hP (q := fun t => embed (α t))
    (congrArg embed hα.initial) (fun _ ht => hv.real_bound H hα hf ht)
  intro t ht
  have hx := hv.side_bound (hv.real_bound H hα hf ht)
  rw [embed_dist] at hx
  have hy := hv.height_bound (disk_real ht)
  rw [height_real, embed_norm] at hy
  have hdiff := embed_deriv (hα.ode t ht)
  have hmul (b y : Pair) : embed (b*y) = embed b * embed y := by simp [embed]
  rw [scaleField,Scheme.ode,height_real,
    he _ _ (hα.range t ht) (by linarith [H.pos]) hy]
  rw [Window.rhs,hmul] at hdiff
  exact hdiff

end Billiards.Optics.CRow
