module

public import Billiards.OpticsGevreyWeight
public import Billiards.OpticsTheorem

@[expose] public section

/-!
# Uniform bounds for the reference arcs

The normalized holomorphic error over one fixed disk controls every
derivative of the reference graphs. The explicit zero-radius comparison
parabolas have constant second derivative.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Billiards.Optics.Gevrey

/-- Derivative bounds on the closed strip used to modify the oval. -/
structure OnStrip (δ : ℝ) (g : ℝ → ℝ) : Prop where
  smooth : ∀ x, |x| ≤ 2*δ → ContDiffAt ℝ ∞ g x
  order : ∀ s : ℝ, 1 < s → ∃ C : ℝ, 1 ≤ C ∧ ∀ j x, |x| ≤ 2*δ →
    ‖iteratedDeriv j g x‖ ≤ weight C s j

theorem add_cost {C D s : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) (j : ℕ) :
    weight C s j + weight D s j ≤ weight (2*max C D) s j := by
  have h₁ := weight_mono (zero_le_one.trans hC) (le_max_left C D) (le_refl s) j
  have h₂ := weight_mono (zero_le_one.trans hD) (le_max_right C D) (le_refl s) j
  have he : (2:ℝ) ≤ 2^(j+1) := le_self_pow₀ (by norm_num) (by omega)
  have hh := weight_nonneg (zero_le_one.trans (hC.trans (le_max_left C D))) s j
  have hq : weight (2*max C D) s j = 2^(j+1) * weight (max C D) s j := by
    unfold weight
    rw [mul_pow (2:ℝ),mul_assoc]
  rw [hq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he hh)
  linarith

theorem OnStrip.add {δ : ℝ} {g u : ℝ → ℝ} (hg : OnStrip δ g) (hu : AllOrders u) :
    OnStrip δ (g+u) := by
  refine ⟨fun x hx => (hg.smooth x hx).add hu.smooth.contDiffAt,?_⟩
  intro s hs
  obtain ⟨C,hC,hg'⟩ := hg.order s hs
  obtain ⟨D,hD,hu'⟩ := hu.order s hs
  refine ⟨2*max C D,by linarith [le_max_left C D],?_⟩
  intro j x hx
  rw [iteratedDeriv_add ((hg.smooth x hx).of_le (by simp)) (hu.smooth.contDiffAt.of_le (by simp))]
  exact (norm_add_le _ _).trans ((add_le_add (hg' j x hx) (hu' j x)).trans (add_cost hC hD j))

theorem quadratic {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) {d : ℝ}
    (hd : ∀ y, HasDerivAt (deriv b) d y) (δ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j x, |x| ≤ 2*δ → ‖iteratedDeriv j b x‖ ≤ weight C 1 j := by
  have hu (j : ℕ) : ∃ M : ℝ, ∀ x, |x| ≤ 2*δ → ‖iteratedDeriv j b x‖ ≤ M := by
    have hc := hb.continuous_iteratedDeriv j (by simp)
    obtain ⟨M,h⟩ := (isCompact_Icc (a := -(2*δ)) (b := 2*δ)).exists_bound_of_continuousOn
      hc.continuousOn
    exact ⟨M,fun x hx => h x (abs_le.mp hx)⟩
  obtain ⟨a,ha⟩ := hu 0
  obtain ⟨e,he⟩ := hu 1
  obtain ⟨c,hc⟩ := hu 2
  let C := max 1 (max a (max e c))
  have hC : 1 ≤ C := le_max_left _ _
  have h₀ : a ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : e ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₂ : c ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hh (n : ℕ) : iteratedDeriv (n+3) b = 0 := by
    induction n with
    | zero =>
      have h : iteratedDeriv 2 b = fun _ => d := by
        rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
        exact funext fun x => (hd x).deriv
      change iteratedDeriv (2+1) b = 0
      rw [iteratedDeriv_succ,h]
      funext x
      simp
    | succ n ih =>
      rw [show n+1+3 = n+3+1 by omega,iteratedDeriv_succ,ih]
      simp
  refine ⟨C,hC,?_⟩
  intro j x hx
  refine le_trans (b := C) ?_ ?_
  · by_cases hj : j ≤ 2
    · interval_cases j
      · exact (ha x hx).trans h₀
      · exact (he x hx).trans h₁
      · exact (hc x hx).trans h₂
    · rw [show j = j-3+3 by omega,hh,Pi.zero_apply,norm_zero]
      exact zero_le_one.trans hC
  · exact (le_self_pow₀ hC (by omega : j+1 ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) (factor_ge j zero_le_one))

theorem disk_cost {w M : ℝ} (hw : 0 < w) (_hM : 0 ≤ M) (j : ℕ) :
    (j.factorial:ℝ)*M/(w/2)^j ≤ weight (max 1 (max M (w/2)⁻¹)) 1 j := by
  let C := max 1 (max M (w/2)⁻¹)
  have hC : 1 ≤ C := le_max_left _ _
  have ha : M ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hb : (w/2)⁻¹ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  change _ ≤ weight C _ _
  rw [weight,Real.rpow_one,pow_succ',div_eq_mul_inv,← inv_pow]
  have ht := mul_le_mul ha (pow_le_pow_left₀ (by positivity) hb j) (by positivity) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg j.factorial))
  exact le_of_eq (by ring)

theorem reference {δ w M d : ℝ} {P : ℂ → ℂ} {g b : ℝ → ℝ}
    (hw : 0 < w) (hδ : δ ≤ w/8)
    (he : ∀ t ∈ Ioo (-2:ℝ) 2, P t = ((g (w*t)-b (w*t):ℝ):ℂ))
    (hp : ∀ z, ‖z‖ < 2 → DifferentiableAt ℂ P z)
    (hm : ∀ z, ‖z‖ < 2 → ‖P z‖ ≤ M)
    (hb : ContDiff ℝ ∞ b) (hd : ∀ y, HasDerivAt (deriv b) d y) :
    OnStrip δ g := by
  have h (x : ℝ) (hx : |x| ≤ 2*δ) :=
    relative_bounds hw (by linarith : |x| ≤ w/4) he hp hm hb.contDiffAt
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm 0 (by simp))
  obtain ⟨C,hC,hb'⟩ := quadratic hb hd δ
  let D := max 1 (max M (w/2)⁻¹)
  have hD : 1 ≤ D := le_max_left _ _
  have hu : 1 ≤ 2*max D C := by linarith [le_max_right D C]
  refine ⟨fun x hx => (h x hx).1,fun s hs => ⟨_,hu,?_⟩⟩
  intro j x hx
  have hz := (h x hx).2 j
  rw [← Real.norm_eq_abs] at hz
  exact (norm_le_norm_sub_add _ (iteratedDeriv j b x)).trans
    ((add_le_add (hz.trans (disk_cost hw hM j)) (hb' j x hx)).trans
      ((add_cost hD hC j).trans (weight_mono (zero_le_one.trans hu) le_rfl hs.le j)))

open CRow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Frame E} {ρ : ℝ} {hr : |ρ| ≤ (1:ℝ)/1024} {A B : ℝ → ℝ}
    {ε L δ : ℝ}

theorem sides (h : Planar f) (H : Scope ε L) (ha : f.Reference hr A B)
    (hs : |ρ| < ε) (hδ : δ ≤ size ε L / 8) : OnStrip δ A ∧ OnStrip δ B := by
  let w := size ε L
  have hw : 0 < w := H.size_pos
  obtain ⟨F,G,hd,he⟩ := h.reference_disks H ha hs hw (le_refl _)
  have hb (z : ℂ) (hz : ‖z‖ < 2) := hd.bound (by linarith [H.one_le]) hw hw
    (by positivity) H.width_bound hz
  exact ⟨reference hw hδ (P := F) (b := leftGraph) (fun _ ht => (he _ ht).1)
    hd.left_hol (fun _ hz => (hb _ hz).1) (by unfold leftGraph; fun_prop) left_curvature,
    reference hw hδ (P := G) (b := rightGraph) (fun _ ht => (he _ ht).2)
      hd.right_hol (fun _ hz => (hb _ hz).2)
      (by unfold rightGraph leftGraph; fun_prop) right_curvature⟩

end Billiards.Optics.Gevrey
