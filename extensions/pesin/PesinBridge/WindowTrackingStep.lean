import PesinBridge.WindowGeometry
import PesinBridge.WindowTracking
import PesinBridge.FastAtoms

/-!
# Backward tracking from a local vertical estimate

A base atom supplies the exponentially decaying inhomogeneous term. The
vertical product bound transports the terminal error to every fixed time,
where it disappears on passage to the limit. This keeps the faster base
rate, up to the prescribed tempering error.
-/

open Filter MeasureTheory Set RenormalisationCLT.Pesin
open scoped Topology

namespace InvariantGraphs

variable {X Z : Type} [MetricSpace X] [MeasurableSpace X] [MetricSpace Z]

/-- Local backward graph-distance recurrence with controlled products.
The choice of the positive coefficients may depend on both endpoints.
Only the block constants have to be uniform. -/
def VerticalWindowBound (μ : Measure X) (f : X ≃ X) (φ : X → Z) (u e : ℝ) : Prop :=
  ∃ (G : X → ℕ) (U : Set X), Measurable G ∧ (∀ᵐ x ∂μ, x ∈ U) ∧
    ∀ J : ℕ, ∃ C D δ : ℝ, 1 ≤ C ∧ 0 < D ∧ 0 < δ ∧
      ∀ x ∈ U, G x ≤ J → ∀ y : X, ∃ L : ℕ → ℝ,
        (∀ i, 0 < L i) ∧
        (∀ i k : ℕ, i ≤ k → ∏ h ∈ Finset.Ico i k, L h ≤
          C * Real.exp (u * ((k : ℝ) - i) + e * i)) ∧
        (let v (i : ℕ) := dist (φ (f.symm^[i] x)) (φ (f.symm^[i] y))
         ∀ i : ℕ, v (i+1) ≤ δ → v i ≤ L i * v (i+1) +
           D * dist (f.symm^[i+1] x) (f.symm^[i+1] y))

variable {μ : Measure X} {f : X ≃ X} {F : Z ≃ Z} {φ : X → Z}
    {P : MeasurablePartition X} {τ t u e c : ℝ}

/-- A measurable outer radius at the base and vertical product estimates
imply tracking at any lifted fast cut strictly below `t - e`. -/
theorem VerticalWindowBound.tracking_of_outer (hv : VerticalWindowBound μ f φ u e)
    (houter : ∃ H : X → ℕ, Measurable H ∧ ∀ᵐ x ∂μ, P.atom x ⊆ Tube f t (H x) x)
    (hφ : Continuous φ) (heq : Function.Semiconj φ f F) (hi : Continuous f.symm)
    (hτ : 0 < τ) (hτt : τ < t - e) (hu : 0 < u) (he : 0 < e) (heu : e ≤ u)
    (huc : u + e < c) (hct : c + e < t) :
    WindowTracking μ f F τ φ P.index c := by
  obtain ⟨G, U, hG, hU, hcoeff⟩ := hv
  obtain ⟨H, hH, hbase⟩ := houter
  let V := {x | x ∈ U ∧ P.atom x ⊆ Tube f t (H x) x}
  refine ⟨fun x => G x + H x, V, hG.add hH, hU.and hbase, ?_⟩
  intro J x y j p q hj hx hy hxy
  obtain ⟨C, D, δ, hC, hD, hδ, hcoeff'⟩ := hcoeff J
  have ht : 0 < t := by linarith only [hτ, hτt, he]
  have hcu : 0 < c - u := by linarith only [huc, he]
  have hD' : 0 < D * ((J : ℝ) + 1) := by positivity
  obtain ⟨R, hR, htail⟩ := windowGeometry_sharp hu he heu huc hct hD' hC
  obtain ⟨N, hN⟩ := htail δ hδ
  have hback : Function.Semiconj φ f.symm F.symm := by
    intro z
    apply F.injective
    rw [← heq, f.apply_symm_apply, F.apply_symm_apply]
  refine ⟨t - e, hτt, R, hR.le, ?_⟩
  filter_upwards [eventually_ge_atTop N] with i hiN
  rw [← hback.iterate_right i p, ← hback.iterate_right i q]
  -- Fix the intermediate time before passing to the limit in the endpoints.
  have hcont := hφ.comp (hi.iterate i)
  have hlim := ((hcont.tendsto p).comp hx).dist ((hcont.tendsto q).comp hy)
  have hterm : Tendsto (fun n => 2 * C * Real.exp (-(c - u) * (j n : ℝ)) +
      R * Real.exp (-(t - e) * i)) atTop (𝓝 (R * Real.exp (-(t - e) * i))) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop.comp hj).const_mul_atTop hcu)
    simpa only [Function.comp_def, neg_mul, mul_zero, zero_add] using
      (h.const_mul (2 * C)).add_const (R * Real.exp (-(t - e) * i))
  apply le_of_tendsto_of_tendsto hlim hterm
  filter_upwards [hj.eventually (eventually_ge_atTop i)] with n hn
  obtain ⟨⟨hxU, hxt⟩, hxJ, hlabel, hterminal⟩ := hxy n
  change G (x n) + H (x n) ≤ J at hxJ
  have hGJ : G (x n) ≤ J := by omega
  have hHJ : H (x n) ≤ J := by omega
  obtain ⟨L, hL, hprod, hstep⟩ := hcoeff' (x n) hxU hGJ (y n)
  let v (k : ℕ) := dist (φ (f.symm^[k] (x n))) (φ (f.symm^[k] (y n)))
  refine hN (j n) (hiN.trans hn) v L (fun _ _ => dist_nonneg)
    (fun k _ => hL k) (fun k l hkl _ => hprod k l hkl) ?_ hterminal i hiN hn
  intro k _ hsmall
  have hb := hxt (show y n ∈ P.atom (x n) from hlabel.symm) (k+1)
  have hscale : Real.exp (-t * ((k+1 : ℕ) : ℝ)) ≤ Real.exp (-t * k) := by
    rw [Real.exp_le_exp, Nat.cast_add, Nat.cast_one]
    linarith only [ht]
  have hrad : (H (x n) : ℝ) ≤ (J : ℝ) + 1 :=
    (Nat.cast_le.mpr hHJ).trans (le_add_of_nonneg_right zero_le_one)
  refine (hstep k hsmall).trans (add_le_add le_rfl ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul hrad hscale
    (Real.exp_pos _).le (by positivity))) hD.le

end InvariantGraphs
