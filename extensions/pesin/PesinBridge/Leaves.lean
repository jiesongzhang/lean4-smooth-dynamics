import PesinBridge.Rates
import SmoothDynamics.FastLeaves
import RenormalisationCLT.Pesin.Unstable.TemperedLeafAssembly

/-!
# Identifying an assembled graph at an intermediate fast cutoff

The chart system may have an expanding slow block. Two admissible rates
straddle the requested cutoff, allowing for distortion in the charts and
their inverses. The hypotheses concern only single charts and chart steps.
-/

open Set Filter Metric
open RenormalisationCLT.PesinCore RenormalisationCLT.PesinCore.DominatedSystem
open RenormalisationCLT.PesinUnstable

namespace SmoothDynamics.Pesin

open FastLeaves

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] {sys : DominatedSystem U S}
  {X : Type*} [PseudoMetricSpace X]

/-- Local data along the negative orbit of `Φ 0 0`. The two step conditions
allow the image of the whole chart ball to be larger than the next one.
Only the overlap of successive charts is used in the inverse direction. -/
structure FastCharts (r₀ r : sys.Rate) (T : X ≃ X) (Φ : ℤ → U × S → X)
    (ρ : ℕ → ℝ) (τ : ℝ) where
  η : ℝ
  ε : ℝ
  K : ℝ
  B : ℝ
  D : ℝ
  eps_nonneg : 0 ≤ ε
  K_nonneg : 0 ≤ K
  B_nonneg : 0 ≤ B
  D_pos : 0 < D
  slow : ∀ i, Real.exp (-η) * ρ i ≤ ρ (i + 1)
  radius : 0 < ρ 0
  tempered : η < r.γ
  lower : r₀.γ ≤ τ - ε
  upper : τ < r.γ - ε
  realizes : RealizesOnBackwardRadii r T Φ ρ
  forward : ∀ i : ℕ, ∀ p : U × S, ‖p‖ < ρ i →
    dist (Φ (-(i : ℤ)) 0) (Φ (-(i : ℤ)) p) ≤ K * Real.exp (ε * i) * ‖p‖
  inverse : ∀ i : ℕ, ∀ z : X, dist (T.symm^[i] (Φ 0 0)) z < D * Real.exp (-τ * i) →
    ∃ p : U × S, ‖p‖ < ρ i ∧ Φ (-(i : ℤ)) p = z ∧
      ‖p‖ ≤ B * Real.exp (ε * i) * dist (T.symm^[i] (Φ 0 0)) z
  overlap : ∀ i : ℕ, ∀ p q : U × S, ‖p‖ < ρ (i + 1) → ‖q‖ < ρ i →
    T (Φ (-((i : ℤ) + 1)) p) = Φ (-(i : ℤ)) q →
      sys.F (-((i : ℤ) + 1)) p = q

variable [CompleteSpace U] [CompleteSpace S]
  {r₀ r : sys.Rate} {T : X ≃ X} {Φ : ℤ → U × S → X} {ρ : ℕ → ℝ} {τ : ℝ}

/-- A forward chart estimate alone gives one inclusion. -/
theorem range_subset_fastLeaf {η K ε : ℝ}
    (hs : ∀ k, Real.exp (-η) * ρ k ≤ ρ (k + 1))
    (hR : RealizesOnBackwardRadii r T Φ ρ)
    (hη : η < r.γ) (hρ : 0 < ρ 0) (hK : 0 ≤ K)
    (hlip : ∀ i : ℕ, ∀ p : U × S, ‖p‖ < ρ i →
      dist (Φ (-(i : ℤ)) 0) (Φ (-(i : ℤ)) p) ≤ K * Real.exp (ε * i) * ‖p‖)
    (hτ : τ < r.γ - ε) :
    range (leafParamOnRadii r T Φ ρ) ⊆ leaf T τ (Φ 0 0) := by
  rintro _ ⟨u, rfl⟩
  obtain ⟨k, _, hk⟩ := exists_preIter_lt_radius_from hs hη hρ u 0
  refine mem_iff_exp_bound.mpr ⟨r.γ - ε, hτ, K * ‖u‖, mul_nonneg hK (norm_nonneg _),
    eventually_atTop.mpr ⟨k, fun i hki => ?_⟩⟩
  simpa only [neg_mul] using
    dist_symm_iterate_leafParamOnRadii_le hs hR hη.le hρ hK hlip hk hki

namespace FastCharts

variable (C : FastCharts r₀ r T Φ ρ τ)
include C

/-- A fast point enters the chart graph at every sufficiently late
backward time. The entry time may depend on the point. -/
theorem eventually_mem_plaque {y : X} (hy : y ∈ leaf T τ (Φ 0 0)) :
    ∀ᶠ n : ℕ in atTop, T.symm^[n] y ∈
      Φ (-(n : ℤ)) '' {p | p ∈ sys.unstableSet r.γ (-(n : ℤ)) ∧ ‖p‖ < ρ n} := by
  have hr : r₀.γ ≤ r.γ :=
    C.lower.trans ((sub_le_self _ C.eps_nonneg).trans
      (C.upper.le.trans (sub_le_self _ C.eps_nonneg)))
  have hsmall := eventually_dist_lt hy C.D_pos
    (R := fun i => C.D * Real.exp (-τ * i)) (Eventually.of_forall fun _ => le_rfl)
  have hunit := eventually_dist_lt hy zero_lt_one
    (R := fun i => Real.exp (-τ * i)) (Eventually.of_forall fun _ => by simp)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsmall.and hunit)
  filter_upwards [eventually_ge_atTop N] with n hn
  have htail (j : ℕ) := hN (n + j) (hn.trans (Nat.le_add_right n j))
  choose z hz he hdist using fun j =>
    C.inverse (n + j) (T.symm^[n + j] y) (htail j).1
  have horb : sys.IsBackwardOrbit (-(n : ℤ)) z := by
    intro j
    have hstep := C.overlap (n + j) (z (j + 1)) (z j)
      (by simpa only [Nat.add_assoc] using hz (j + 1)) (hz j)
    rw [show -(n : ℤ) - (j : ℤ) - 1 = -(((n + j : ℕ) : ℤ) + 1) by push_cast; ring]
    apply hstep
    have e := he (j + 1)
    rw [← Nat.add_assoc, Nat.cast_add (n + j) 1, Nat.cast_one] at e
    rw [e, he j, Function.iterate_succ_apply', Equiv.apply_symm_apply]
  have hg : GrowthBounded r₀.γ z := by
    refine ⟨C.B * Real.exp (-(r₀.γ * n)), fun j => ?_⟩
    calc
      ‖z j‖ ≤ C.B * Real.exp (C.ε * (n + j : ℕ)) * Real.exp (-τ * (n + j : ℕ)) :=
        (hdist j).trans (mul_le_mul_of_nonneg_left (htail j).2.le
          (mul_nonneg C.B_nonneg (Real.exp_pos _).le))
      _ = C.B * Real.exp (-((τ - C.ε) * (n + j : ℕ))) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ C.B * Real.exp (-(r₀.γ * (n + j : ℕ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (neg_le_neg (mul_le_mul_of_nonneg_right C.lower (Nat.cast_nonneg _)))) C.B_nonneg
      _ = _ := by rw [Nat.cast_add, mul_add, neg_add, Real.exp_add, mul_assoc]
  have hp : z 0 ∈ sys.unstableSet r₀.γ (-(n : ℤ)) := ⟨z, rfl, horb, hg⟩
  have hp' := (sys.mem_unstableSet_iff r₀ _ _).mp hp
  rw [graphMap_eq_of_rate_le r₀ r hr] at hp'
  exact ⟨z 0, ⟨(sys.mem_unstableSet_iff r _ _).mpr hp', hz 0⟩, he 0⟩

/-- The strict ambient cutoff selects exactly the assembled graph. -/
theorem range_eq_leaf :
    range (leafParamOnRadii r T Φ ρ) = leaf T τ (Φ 0 0) := by
  refine Subset.antisymm (range_subset_fastLeaf C.slow C.realizes C.tempered
    C.radius C.K_nonneg C.forward C.upper) ?_
  intro y hy
  obtain ⟨n, hn⟩ := (C.eventually_mem_plaque hy).exists
  rw [range_leafParamOnRadii C.slow C.realizes C.tempered C.radius]
  exact mem_iUnion.mpr ⟨n, _, hn, T.right_inv.iterate n y⟩

end FastCharts
end SmoothDynamics.Pesin
