import TheoremBBridge.AmbientBound
import TheoremBBridge.AmbientGeometry
import TheoremBBridge.AmbientCombine
import TheoremBBridge.NeutralFlag
import TheoremBBridge.SpectrumMetric

/-!
# Addition as a lower bound in the presence of zero exponents

On a single compact Riemannian manifold, the sum of the terminal
conditional dimensions is bounded by the ambient lower Hausdorff
dimension. No assumption on zero Lyapunov exponents or on the dimension
of the centre is made. This comparison is for a single measure.
-/

open MeasureTheory Filter Set Bundle Manifold ErgodicTheory.Entropy
open InvariantGraphs (Label)
open InvariantGraphs.TwoSided.Counting
open SmoothDynamics.GraphDimension SmoothDynamics.Frame
open scoped ENNReal NNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X} {α : ℝ}
    {k l q r : ℕ} {U D : Set X} {lam : Fin k → ℝ} {ρ : Fin l → ℝ}
    {W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x)}
    {E : ∀ x : X, Fin l → Submodule ℝ (TangentSpace I(d) x)}
    {L A : ℕ → Label X} {δ ε : ℕ → ℝ}

omit [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X] in
theorem UnstableFlag.dimension_zero_of_entropy_zero
    (G : UnstableFlag μ T U lam W q L δ) (hz : ksEntropy μ T = 0) : δ q = 0 := by
  have hsum := G.total.symm.trans hz
  rw [← EReal.coe_zero, EReal.coe_eq_coe_iff] at hsum
  have hn (i : Fin k) (hi : i ∈ Finset.univ.filter fun j => 0 < lam j) :
      0 ≤ lam i * (δ (i.val+1) - δ i.val) := by
    have h := (Finset.mem_filter.mp hi).2
    exact mul_nonneg h.le (G.step i h).1
  have hstep := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hsum
  suffices h : ∀ i ≤ q, δ i = 0 from h q le_rfl
  intro i
  induction i with
  | zero => exact fun _ => G.zero
  | succ i ih =>
    intro hi
    let j : Fin k := ⟨i,hi.trans G.length⟩
    have hj := (G.positive j).mpr hi
    have h := hstep j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hj.ne')).trans (ih (by omega))

omit [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X] in
private theorem nonempty_flag (G : UnstableFlag μ T U lam W q L δ)
    (hp : ksEntropy μ T ≠ 0) : q ≠ 0 := by
  rintro rfl
  exact hp (G.endpoint.symm.trans EReal.coe_zero)

/-- Terminal dimensions add as a lower bound for arbitrary tangent flags
associated with the same ergodic probability in opposite time directions. -/
theorem UnstableFlag.lower_sum (G : UnstableFlag μ T U lam W q L δ)
    (H : UnstableFlag μ T.symm D ρ E r A ε)
    (S : TangentSpectrum μ T U lam W) (R : TangentSpectrum μ T.symm D ρ E)
    (ht : Ergodic T μ) (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    (hh : ChartHolder d T α) :
    ENNReal.ofReal (δ q + ε r) ≤ lowerHD μ := by
  have hks := ksEntropy_symm (T := T) ht.toMeasurePreserving
  by_cases hz : ksEntropy μ T = 0
  · rw [G.dimension_zero_of_entropy_zero hz, H.dimension_zero_of_entropy_zero (hks.trans hz)]
    simp
  have ht' := Ergodic.symm (e := T) ht
  obtain ⟨⟨a,ha,hu⟩, hq⟩ := G.ambient_tests S ht hf hi hh (nonempty_flag G hz)
  obtain ⟨⟨b,hb,hs⟩, hp⟩ := H.ambient_tests R ht' hi hf (hh.inverse hf hi)
    (nonempty_flag H (fun he => hz (hks.symm.trans he)))
  obtain ⟨_, hL⟩ := smooth_lipschitz hf
  obtain ⟨_, hJ⟩ := smooth_lipschitz hi
  exact hu.lower hs (hp _ (half_pos ha)) (hq _ (half_pos hb))
    (half_lt_self ha) (half_lt_self hb) ht ht' hL hJ G.profile.terminal_dimension
    H.profile.terminal_dimension

/-- The two flags and their ambient dimension bounds, with all zero
exponents retained in their respective tangent splittings. -/
theorem general_lower_dimension (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hi : ContMDiff I(d) I(d) 1 T.symm)
    (hh : ChartHolder d T α) :
    ∃ (k l q r : ℕ) (lam : Fin k → ℝ) (ρ : Fin l → ℝ) (U D : Set X)
      (W : ∀ x : X, Fin k → Submodule ℝ (TangentSpace I(d) x))
      (E : ∀ x : X, Fin l → Submodule ℝ (TangentSpace I(d) x))
      (L A : ℕ → Label X) (δ ε : ℕ → ℝ),
      TangentSpectrum μ T U lam W ∧ TangentSpectrum μ T.symm D ρ E ∧
      UnstableFlag μ T U lam W q L δ ∧ UnstableFlag μ T.symm D ρ E r A ε ∧
      ENNReal.ofReal (δ q + ε r) ≤ lowerHD μ ∧ lowerHD μ ≤ d := by
  obtain ⟨⟨_, _, _, _, _, _, _, S, G⟩, ⟨_, _, _, _, _, _, _, R, H⟩, _⟩ :=
    ledrappier_young_two_sided_general ht hf hi hh
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, S, R, G, H,
    G.lower_sum H S R ht hf hi hh, riemannian_lowerHD_le (d := d) μ⟩

end LedrappierYoung
