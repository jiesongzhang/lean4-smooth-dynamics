import PesinBridge.Rates
import RenormalisationCLT.Pesin.Unstable.LeafAssembly

/-!
# Fast discs across a spectral gap

The slow block can expand. We prescribe the cutoff τ before choosing the
size of the perturbation. The set used below is defined by orbits of the
actual local maps, independently of any choice of a cutoff extension.
-/

open Filter Topology Metric
open RenormalisationCLT.PesinCore RenormalisationCLT.PesinCore.DominatedSystem
open RenormalisationCLT.PesinUnstable

namespace SmoothDynamics.Pesin

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] {sys : DominatedSystem U S}

/-- Every prescribed rate strictly inside the linear gap is admissible
for all sufficiently small perturbations. -/
theorem admissible_near_zero {a b t : ℝ} (hb : b < t) (ha : t < a) :
    ∀ᶠ δ : ℝ in 𝓝 0, Real.exp b + δ < Real.exp t ∧
      Real.exp (t - a) + δ * Real.exp (-t) < 1 := by
  have hc : ContinuousAt (fun d : ℝ => Real.exp b + d) 0 := by fun_prop
  have hd : ContinuousAt (fun d : ℝ => Real.exp (t - a) + d * Real.exp (-t)) 0 := by
    fun_prop
  exact (hc.eventually_lt_const (by simpa using Real.exp_lt_exp.mpr hb)).and
    (hd.eventually_lt_const (by simpa using Real.exp_lt_one_iff.mpr (sub_neg.mpr ha)))

/-- Two rates that leave room for both chart distortions. -/
theorem exists_margin {a b τ ε : ℝ} (hb : b < τ - ε) (ha : τ + ε < a) (he : 0 ≤ ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ T : DominatedSystem U S, T.a = a → T.b = b → (T.δ : ℝ) < d →
      ∃ r s : T.Rate, r.γ ≤ τ - ε ∧ τ < s.γ - ε ∧ T.theta < 1 := by
  obtain ⟨t, ht, ht'⟩ := exists_between ha
  have h₁ := admissible_near_zero hb (show τ - ε < a by linarith)
  have h₂ := admissible_near_zero (show b < t by linarith) ht'
  have hc : ContinuousAt (fun d : ℝ => Real.exp b + 3 * d) 0 := by fun_prop
  have h₃ := hc.eventually_lt_const
    (show Real.exp b + 3 * (0 : ℝ) < Real.exp a by
      simpa using Real.exp_lt_exp.mpr (show b < a by linarith))
  obtain ⟨d, hd, hx⟩ := Metric.eventually_nhds_iff_ball.mp (h₁.and (h₂.and h₃))
  refine ⟨d, hd, ?_⟩
  rintro T rfl rfl hδ
  obtain ⟨⟨hs, hu⟩, ⟨hs', hu'⟩, hgap⟩ := hx (T.δ : ℝ)
    (by simpa only [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg T.δ.coe_nonneg] using hδ)
  let r : T.Rate := ⟨τ - ε, hs, hu⟩
  let s : T.Rate := ⟨t, hs', hu'⟩
  exact ⟨r, s, le_rfl, show τ < t - ε by linarith, theta_lt_one r hgap⟩

/-- This predicate has no reference to a cut-off map or an invariant graph. -/
def fastDisc (f : ℤ → U × S → U × S) (ρ τ : ℝ) (n : ℤ) : Set (U × S) :=
  {p | ∃ (γ : ℝ) (z : ℕ → U × S), τ < γ ∧ z 0 = p ∧
    (∀ k : ℕ, f (n - k - 1) (z (k + 1)) = z k) ∧
    (∀ k, ‖z k‖ ≤ ρ) ∧ GrowthBounded γ z}

variable [CompleteSpace U] [CompleteSpace S] [FiniteDimensional ℝ U]

/-- At the zero orbit every finite tangent graph is horizontal. The
geometric error estimate for the graph transform then gives tangency. -/
theorem tangent_at_center (r : sys.Rate) (hθ : sys.theta < 1)
    (hc : ∀ n, ContDiff ℝ 1 (sys.h n)) (hz : ∀ n, fderiv ℝ (sys.h n) 0 = 0)
    (n : ℤ) : fderiv ℝ (graphMap r n) 0 = 0 := by
  have hstep (i : ℤ) : sys.graphTransform i 0 0 = 0 := by
    have h : sys.blockN i 0 0 = 0 := by ext u; simp [blockN_apply]
    rw [graphTransform, h, ContinuousLinearMap.zero_comp]
  have hflat (k : ℕ) (i : ℤ) : plane r k i 0 = 0 := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => simp only [plane, pre_zero, gpt_zero, hz, ih, hstep]
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (theta_nonneg r) hθ)
  intro k
  simpa only [hflat, sub_zero] using norm_fderiv_graphMap_sub_plane r
    (fun i => (hc i).differentiable one_ne_zero) hθ n 0 k

/-- In a gap with a positive fast cutoff, the local fast disc retains
the original Hölder exponent. No extra bunching hypothesis is needed. -/
theorem fastDisc_regular (r s : sys.Rate) {τ ρ H β : ℝ}
    (hr : r.γ ≤ τ) (hs : τ < s.γ) (hτ : 0 ≤ τ)
    (hθ : sys.theta < 1) (hc : ∀ n, ContDiff ℝ 1 (sys.h n))
    (hz : ∀ n, fderiv ℝ (sys.h n) 0 = 0)
    (hH : 0 ≤ H) (hβ : 0 < β)
    (hh : ∀ n p q, ‖fderiv ℝ (sys.h n) p - fderiv ℝ (sys.h n) q‖ ≤ H * ‖p - q‖ ^ β)
    (f : ℤ → U × S → U × S) (hf : ∀ n p, ‖p‖ ≤ ρ → f n p = sys.F n p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℤ, ∃ ψ : U → S,
      fastDisc f ρ τ n = (fun u => (u, ψ u)) '' closedBall 0 ρ ∧
      ψ 0 = 0 ∧ fderiv ℝ ψ 0 = 0 ∧ LipschitzWith 1 ψ ∧ ContDiff ℝ 1 ψ ∧
      ∀ u v, ‖fderiv ℝ ψ u - fderiv ℝ ψ v‖ ≤ K * ‖u - v‖ ^ β := by
  have hl : 1 ≤ sys.lam := (Real.one_le_exp (hτ.trans hs.le)).trans (exp_le_lam s)
  have hb := hθ.trans_le (Real.one_le_rpow hl hβ.le)
  refine ⟨2 * H / (sys.lam * (sys.lam ^ β - sys.theta)), ?_, fun n => ?_⟩
  · have := sub_pos.mpr hb
    have : 0 < sys.lam := r.pos
    positivity
  refine ⟨graphMap r n, ?_, graphMap_zero r n, tangent_at_center r hθ hc hz n,
    graphMap_lipschitz r n, contDiff_graphMap r hc hθ n,
    holder_fderiv_graphMap r (fun i => (hc i).differentiable one_ne_zero) hθ hH hβ.le hh hb n⟩
  rw [← localDisc_eq_image]
  exact Set.ext fun p => (localDisc_iff_strict_rate r s hr hs hτ f hf n p).symm

end SmoothDynamics.Pesin
