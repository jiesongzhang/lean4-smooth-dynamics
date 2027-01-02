/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
import SmoothDynamics

/-! Regression tests using only the public umbrella import. -/

open SmoothDynamics MeasureTheory Metric Set
open scoped Topology NNReal ENNReal

section
variable {X : Type*} [MetricSpace X]

/-- The logarithm at zero must put the center in its own fast set for every cutoff. -/
example (T : X ≃ X) (τ : ℝ) (x : X) : x ∈ FastLeaves.leaf T τ x :=
  FastLeaves.mem_self T τ x

/-- The identity map admits no distinct backward-asymptotic pair. -/
example (τ : ℝ) (hτ : 0 ≤ τ) (x : X) : FastLeaves.leaf (Equiv.refl X) τ x = {x} := by
  ext y
  constructor
  · intro h
    have ht := FastLeaves.dist_tendsto_zero h hτ
    have he : x = y := by simpa using ht
    exact he.symm
  · rintro (rfl : y = x)
    exact FastLeaves.mem_self _ _ _

/-- Conditioning on a label assigns positive probability to its own fiber
even when individual fibers have zero ambient probability. -/
example [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, 0 < (ConditionalPlaques.law μ id x).real {x} := by
  apply ConditionalPlaques.ae_pos_of_relative_nhds measurable_id
  exact ae_of_all μ fun _ ↦ self_mem_nhdsWithin

/-- The diagonal section of the first projection preserves lower dimension. -/
example [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) :
    GraphDimension.lowerHD (μ.map (fun x ↦ (x, x))) = GraphDimension.lowerHD μ := by
  have hl : LipschitzWith 1 (fun x : X ↦ (x, x)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp [Prod.dist_eq]
  have hp : LipschitzWith 1 (Prod.fst : X × X → X) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa only [NNReal.coe_one, one_mul, Prod.dist_eq] using
      (le_max_left (dist x.1 y.1) (dist x.2 y.2))
  exact le_antisymm (GraphDimension.lowerHD_map_le_of_lipschitz hl)
    (GraphDimension.lowerHD_le_of_section hl.continuous.measurable.aemeasurable
      hp (ae_of_all _ fun _ ↦ rfl))

end

/-- A rate comparison keeps the sign of a negative exponent. -/
example {u v : ℕ → ℝ} (hu : GrowthTransport.HasRate u (-2))
    (hv : GrowthTransport.HasRate v (-1)) (C : ℝ) (hC : 0 < C) :
    ¬ ∀ᶠ n in Filter.atTop, v n ≤ C * u n := by
  intro h
  exact (by norm_num : ¬ (-1 : ℝ) ≤ -2) (hv.le_of_bounded hu hC h)

/-- The linear saddle with multipliers 1/2 and 2 has a stable graph through zero. -/
example : ∃ g : ℝ → ℝ, LipschitzWith (1 / 2) g ∧ ∀ z : ℝ × ℝ,
    Filter.Tendsto (fun n : ℕ ↦ (fun p : ℝ × ℝ ↦ (p.1 / 2, 2 * p.2))^[n] z)
      Filter.atTop (𝓝 0) ↔ z.2 = g z.1 := by
  let F (p : ℝ × ℝ) := (p.1 / 2, 2 * p.2)
  have h : StableGraph.IsCrossContracting F (1 / 2) := by
    refine ⟨by norm_num, fun z w ↦ ?_, fun z w ↦ ?_, fun s u ↦ ⟨u / 2, ?_⟩⟩
    · simp only [F, Prod.dist_eq, Real.dist_eq, ← sub_div, abs_div]
      norm_num
      rw [div_eq_mul_inv, mul_comm, one_div]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      simp only [F, Real.dist_eq, ← mul_sub, abs_mul]
      norm_num
      ring_nf
      exact le_rfl
    · simp only [F]
      ring
  exact h.exists_stableGraph (w := 0) (by simp [Function.IsFixedPt, F])

/-- At a periodic point the derivative of the double period is the square. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E}
    (hf : Differentiable ℝ f) {x : E} {n : ℕ} (hx : f^[n] x = x) :
    fderiv ℝ f^[n + n] x = (fderiv ℝ f^[n] x).comp (fderiv ℝ f^[n] x) := by
  rw [DerivativeCocycle.fderiv_iterate_add hf, hx]

section
open Subordinate ConditionalCylinder ConditionalPlaques

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : X ≃ X}

/-- A past name satisfies the two-step mass rule without a generator assumption. -/
example (hT : MeasurePreserving T μ μ) (hi : Measurable T.symm)
    {a : X → Bool} (ha : Measurable a) :
    ∀ᵐ x ∂μ, mass μ T (past T a) x 2 =
      mass μ T (past T a) x 1 * mass μ T (past T a) (T x) 1 := by
  filter_upwards [ae_add hT (measurable_past hi ha) (increasing T a)] with x hx
  exact hx 1 1

/-- A single conull set suffices for every radius at the moving center. -/
example [MetricSpace X] [OpensMeasurableSpace X] (hT : MeasurePreserving T μ μ)
    {a : X → Bool} (ha : Measurable a) :
    ∀ᵐ x ∂μ, ∀ r : ℝ, law μ (a ∘ T) x (T ⁻¹' ball (T x) r) =
      law μ a (T x) (ball (T x) r) := by
  filter_upwards [ConditionalTransport.ae_map_law hT ha] with x hx r
  rw [← Measure.map_apply hT.measurable measurableSet_ball, hx]

/-- The compact construction supplies subordinate names at rate 1/2. -/
example [MetricSpace X] [CompactSpace X] [BorelSpace X] (hT : Measurable T)
    (hi : MeasurePreserving T.symm μ μ) (hc : ContractsPast T 1 (1 / 2)) :
    ∃ k : ℕ, ∃ a : X → Fin k → Bool, LocallySubordinate μ T 1 (1 / 2) (past T a) := by
  obtain ⟨k, a, _, _, _, _, hs⟩ := exists_subordinate hT hi zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hc
  exact ⟨k, a, hs⟩

/-- A mass decay rate of 1 at radius decay rate 2 yields local dimension 1/2
also after restricting to any ball of positive radius. -/
example [MetricSpace X] [OpensMeasurableSpace X] {x : X} {r : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hr : GrowthTransport.HasRate r (-2))
    (hm : GrowthTransport.HasRate (fun n ↦ μ.real (ball x (r n))) (-1)) :
    LocalDimension.HasLocalDimension (μ.restrict (ball x R)) x (1 / 2) :=
  (EntropyDimension.localDimension_of_rates (by norm_num : (0 : ℝ) < 2) hr hm).restrict
    (ball_mem_nhds x hR)

end

open PesinBlocks in
/-- The lower radius estimate applies to backward iterates with the same loss. -/
example {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} {c : X → ℝ} {ε : ℝ} {x : X}
    (hx : Regular T c ε x) (hε : 0 ≤ ε) (n : ℕ) :
    radius T c ε x * Real.exp (-ε * n) ≤ radius T c ε (T.symm^[n] x) := by
  simpa only [orbit_neg_natCast, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast] using
    (hx.radius_bounds hε (-n)).1

/-- A full-length rectangle is exactly the ordinary past cylinder, even
if nothing is assumed about the symbols or the underlying measure. -/
example {X I J : Type*} (T : X ≃ X) (p : X → I) (b : I → J) (x : X) (n : ℕ) :
    TwoSpeed.rect T p b x n n = ConditionalCylinder.atom T (Subordinate.past T p) x n :=
  TwoSpeed.rect_diag T p b x n

/-- For a pure exponential, positive growth survives summing all preceding terms. -/
example (a : ℝ) (ha : 0 < a) :
    GrowthTransport.HasRate
      (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), Real.exp (a * i)) a :=
  (GrowthTransport.hasRate_exp a).partial_sum ha (fun _ => (Real.exp_pos _).le)

/-- If all nonzero parameters contract in the tube, no escape is possible. -/
example {X : Type*} [TopologicalSpace X] {D : Set X} {v : ℕ → X → ℝ} {s η : ℝ}
    (H : ConeRates.Tube D v s η) (h : ∀ n, ∀ x ∈ D, H.u n x = 0) :
    ConeRates.Decay D v s := H.no_expanding h

/-- Shear one circle factor by a measurable function of another. -/
example {g : TorusShear.UnitCircle → TorusShear.UnitCircle} (hg : Measurable g) :
    MeasurePreserving (TorusShear.shear (0 : Fin 3) 2 (by decide) g) volume volume :=
  TorusShear.shear_preserving _ hg

/-- No continuity of the assigned velocity is needed. -/
example {u : ℝ → ℝ} {a b K : ℝ}
    (hu : ∀ t ∈ Icc a b, ∃ k : ℝ, HasDerivAt u k t ∧ |k| ≤ K) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |u s - u t| ≤ K * |s - t| :=
  (slope_bound hu).2

section Manifold
open Manifold Bundle

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "I" => 𝓘(ℝ, E)

variable {M : Type} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace E M] [IsManifold I 1 M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- On a compact surface the estimate has the ordinary quadratic exponent. -/
example [IsRiemannianManifold I M] {μ : Measure M}
    (h : RiemannianVolume.SmoothPositiveVolume E μ volume) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : M, ∀ r : ℝ, 0 < r → μ.real (ball x r) ≤ C * r ^ 2 := by
  simpa using RiemannianVolume.euclidean_ball_bound h

/-- Automatic frame selection gives bounded measurable derivative coordinates. -/
example {f : M → M} (hf : ContMDiff I I 1 f) :
    let a := Frame.choose 2 M
    Measurable (Frame.mat a a f) ∧ ∃ C : ℝ, 0 < C ∧ ∀ x, ‖Frame.mat a a f x‖ ≤ C :=
  Frame.mat_spec _ _ hf

end Manifold

/-- With no variation and unit distortion both speeds equal the center mean. -/
example {k : ℕ} {q J l h : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hlh : l ≤ h)
    (a : SmoothDynamics.JacobianSample k 0 q 1 J l h) : l = J ∧ h = J := by
  have b := a.compare le_rfl hq hq' le_rfl
  simp only [zero_div, Real.exp_zero, one_mul, div_one] at b
  exact ⟨le_antisymm (hlh.trans b.2) b.1, le_antisymm b.2 (b.1.trans hlh)⟩

section RankOne
open SmoothDynamics.RankOne

/-- Two atlases satisfying the orbit test label the same points uniquely. -/
example {X E J : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedAddCommGroup J]
    {F : X → X} {p : X → E → X} {q : X → J → X}
    (P : Coarse.StableAtlas F p) (Q : Coarse.StableAtlas F q) (x : X) (z : E) :
    ∃! w, q x w = p x z := by
  obtain ⟨f, hf⟩ := P.transition Q
  exact ⟨f x z, hf x z, fun w hw ↦ Q.inject x (hw.trans (hf x z).symm)⟩

/-- The real stable set of a hyperbolic element is a subspace invariant
under every lattice direction, including the elements on walls. -/
example {k : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] (A : Multiplicative (Fin k → ℤ) →* (U ≃L[ℝ] U))
    (a : Fin k → ℤ) (ha : ModelHyperbolic (Coarse.realAction A (Multiplicative.ofAdd a))) :
    ∃ V : Submodule ℝ U, (∀ m, MapsTo (A m) (V : Set U) V) ∧
      ∀ x, x ∈ V ↔ Filter.Tendsto (fun n : ℕ ↦ (A (Multiplicative.ofAdd a))^[n] x)
        Filter.atTop (𝓝 0) := by
  obtain ⟨V, C, _, _, _, hc, _, h⟩ := Coarse.exists_stable_summand (A := A) (a := a) ha
  refine ⟨V, ?_, h⟩
  intro m x hx
  have he : (C m ⟨x, hx⟩ : U) = A m x := hc m ⟨x, hx⟩
  rw [← he]
  exact (C m ⟨x, hx⟩).property

/-- A squared loss with a ratio of one half still gives a null sequence. -/
example : Filter.Tendsto (fun n : ℕ ↦ 3 * (1 + (n : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ n)
    Filter.atTop (𝓝 0) :=
  polynomial_geometric_tendsto 3 2 (by norm_num) (by norm_num)

/-- If the retained coordinate is constant, the jet identity is still exact. -/
example {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : X → V) (o : X) (P : V →ₗ[ℝ] V)
    (h : ∀ v ∈ endpointSpan H (fun _ ↦ o), P v = v)
    (hk : errorSpan H (fun _ ↦ o) ≤ LinearMap.ker P) (x : X) :
    P (H x) = H o :=
  projection_formula H (fun _ ↦ o) P h hk x

/-- A neutral Jordan block can survive with its generalized vector.
The quadratic graph determines the action on arbitrary off-graph vectors. -/
example : ∃! P : JordanWall.V →ₗ[ℝ] JordanWall.V,
    ∀ x, P (JordanWall.H x) = JordanWall.H (JordanWall.π x) := by
  obtain ⟨P, _, hp⟩ := JordanWall.exists_projection
  refine ⟨P, hp, fun Q hq ↦ ?_⟩
  apply LinearMap.ext
  rintro ⟨⟨u, z⟩, w⟩
  exact (JordanWall.off_graph Q hq u w z).trans (JordanWall.off_graph P hp u w z).symm

/-- A strict inequality is available even when the first trial order
falls exactly on the spectral circle. -/
example : ∃ d : ℕ, 1 < d ∧ (4 : ℝ) * (1 / 2 : ℝ) ^ d < 1 :=
  exists_cut_order 4 (by norm_num) (by norm_num)

/-- The first commutator in a Heisenberg triple gives a null line. -/
example (p : Checks.Mat → ℝ) (h : Continuous p)
    (hi : ∀ w : Checks.Mat, p ((1 + Checks.X) * w * (1 - Checks.X)) = p w) :
    ∀ t : ℝ, p (t • Checks.Z) = p 0 :=
  Checks.heisenberg_central h hi

/-- The same inverse charts straighten both plaques and work for
every order of convergence on every compact subdomain. -/
example {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {d : Set X} {v : X → E → E} {C : ℕ → ℝ}
    (P : DensePlaques v d (ball 0 1) C) (hfix : ∀ x ∈ d, v x 0 = 0)
    (hid : ∀ x ∈ d, ∀ z ∈ ball 0 1, v x (v x z) = v x z) :
    ∃ (s : ℝ) (e : X → E → E), 0 < s ∧
      (∀ i, ∀ y ∈ ball 0 s, v i (e i y) = e i (fderiv ℝ (v i) 0 y)) ∧
      ∀ i k, ∀ K ⊆ ball (0 : E) s, IsCompact K →
        TendstoUniformlyOn (fun x ↦ iteratedFDeriv ℝ k (e x))
          (iteratedFDeriv ℝ k (e i)) (𝓝 i) K := by
  obtain ⟨s, t, e, B, hs, ht, _, hD, h⟩ := P.uniform_children hfix hid
  refine ⟨s, e, hs, fun i y hy ↦ ((h i).2.2 y hy).2.1, ?_⟩
  intro i k K hK hc
  exact hD.uniform_iteratedFDeriv_on_compact k i hc (hK.trans (ball_subset_ball ht.le))

open scoped ContDiff Manifold

/-- The compact manifold theorem supplies the separation scale. No
expansivity or bi-Lipschitz bound on the marking is assumed. -/
example {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [MetricSpace M] [CompactSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (g : M ≃ₘ⟮I, I⟯ M) (h : IsAnosov I g) :
    ∃ ε > 0, ∀ p q : M, (∀ n : ℕ, dist (g^[n] p) (g^[n] q) < ε) →
      (∀ n : ℕ, dist (g.symm^[n] p) (g.symm^[n] q) < ε) → p = q := by
  obtain ⟨ε, he⟩ := h.expansive
  exact ⟨ε, he.1, he.2⟩

/-- The triangular return `T(y,w) = y + 2w` has fixed section `-y`.
Here we recover it using the abstract fixed-section theorem. -/
example : ∃ s : ℝ → ℝ, ContDiffAt ℝ ∞ s 0 ∧ ∀ᶠ y in 𝓝 0, s y = -y := by
  let T := ContinuousLinearMap.fst ℝ ℝ ℝ + (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have h (v : ℝ) (he : fderiv ℝ T 0 (0, v) = v) : v = 0 := by
    rw [T.hasFDerivAt.fderiv] at he
    change (0 : ℝ) + 2 * v = v at he
    linarith
  obtain ⟨s, _, hs, hf, _⟩ := fixed_section T.contDiff.contDiffAt (map_zero T) h
  refine ⟨s, hs, ?_⟩
  filter_upwards [hf] with y hy
  change y + 2 * s y = s y at hy
  linarith

/-- The scalar obstruction gives smoothness of an unknown real
factor without requiring even a continuity assumption on it. -/
example {a b : ℝ → ℝ → ℝ} {f : ℝ → ℝ} (ha : LocalSlices a (Ioo (-1) 1))
    (hb : LocalSlices b (Ioo (-1) 1))
    (hid : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ Ioo (-1 : ℝ) 1, f x * f y = a x y - b y x) :
    ContDiffAt ℝ ∞ f 0 :=
  (real_smooth_of_two_copies isOpen_Ioo ha hb hid).contDiffAt
    (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)

end RankOne

open SmoothDynamics.RankOne Function Set Filter Topology Manifold
open scoped ContDiff Manifold

namespace PlaneTranslations

local notation "Γ" => Multiplicative ℝ × Multiplicative ℝ
private abbrev vertical : Subgroup Γ := (⊥ : Subgroup (Multiplicative ℝ)).prod ⊤

noncomputable def action : Γ →* Equiv.Perm (ℝ × ℝ) where
  toFun t := Equiv.addLeft (t.1.toAdd, t.2.toAdd)
  map_one' := by ext x <;> simp
  map_mul' s t := by ext x <;> simp [add_assoc]

theorem maximal : IsMaximalFactor action vertical Prod.fst := by
  refine ⟨isQuotientMap_fst, ?_, ?_⟩
  · intro y
    have h : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {y} = range fun t : ℝ ↦ (y, t) := by
      ext x
      rcases x with ⟨u, v⟩
      simp [eq_comm]
    rw [h]
    exact isPathConnected_range (continuous_const.prodMk continuous_id)
  · rintro ⟨u, v⟩ ⟨w, z⟩
    constructor
    · intro h
      refine h (fun x y ↦ x.1 = y.1) ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
        (isClosed_eq (continuous_fst.fst) (continuous_snd.fst)) ?_
      rintro ⟨⟨s, t⟩, hs, _⟩ x
      change s = 1 at hs
      simp [action, hs]
    · intro h
      change u = w at h
      subst w
      let t : vertical := ⟨(1, Multiplicative.ofAdd (z - v)), rfl, trivial⟩
      have he : action t (u, v) = (u, z) := by simp [action, t]
      rw [← he]
      exact OrbitRelated.of_action _ t _

/-- Recover the smooth horizontal action from the vertical fibers of
the translation action on the plane. No transition maps are supplied. -/
example : ∃ _ : ChartedSpace ℝ ℝ, IsManifold 𝓘(ℝ) ∞ ℝ ∧
    IsSubmersion 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.fst : ℝ × ℝ → ℝ) ∧
    ∃ b : (Γ ⧸ vertical) →* (ℝ ≃ₜ ℝ), (∀ t : Γ, ∀ x : ℝ, b t x = t.1.toAdd + x) ∧
      ∀ t : Γ ⧸ vertical, ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (b t) := by
  have ha (t : Γ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (action t) :=
    contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)
  have hp : ProductPatch 𝓘(ℝ, ℝ × ℝ) ℝ (Prod.fst : ℝ × ℝ → ℝ)
      (OpenPartialHomeomorph.refl ℝ) := by
    intro x _
    refine IsSubmersionAtOfComplement.mk_of_charts (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))
      (.refl _) (.refl _) (mem_univ _) (mem_univ _) ?_ ?_ (fun _ _ ↦ mem_univ _) ?_
    · rw [← chartAt_self_eq (x := x)]
      exact IsManifold.chart_mem_maximalAtlas _
    · rw [← chartAt_self_eq (x := x.1)]
      exact IsManifold.chart_mem_maximalAtlas _
    · exact fun _ _ ↦ rfl
  obtain ⟨a, hm, hs, b, ⟨hb, hsm⟩, _⟩ := maximal.smooth_base ha
    (fun _ ↦ OpenPartialHomeomorph.refl ℝ) (fun _ ↦ mem_univ _) (fun _ ↦ hp)
  exact ⟨a, hm, hs, b, fun t x ↦ hb t (x, 0), hsm⟩

end PlaneTranslations

section SpanningLines

open SmoothDynamics.RankOne Filter
open scoped ContDiff

/-- Straight lines through a bounded set have uniform estimates.
Taking any spanning set of directions is enough. -/
example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {L : Set (ℝ →L[ℝ] E)}
    (hL : Submodule.span ℝ ((fun A : ℝ →L[ℝ] E ↦ A 1) '' L) = ⊤)
    (hc : ContinuousOn f (ball 0 1))
    (h : ∀ A ∈ L, UniformlySmooth (fun x : ball (0 : E) 1 ↦ fun t ↦ f (x.val + A t))) :
    ContDiffAt ℝ ∞ f 0 := by
  apply contDiffAt_of_spanning (ball_mem_nhds _ zero_lt_one) hc zero_lt_one le_rfl
  apply top_unique
  rw [← hL]
  apply Submodule.span_mono
  rintro _ ⟨A, hA, rfl⟩
  refine ⟨fun x t ↦ x + A t, fun _ ↦ A 1, 0, rfl, by simp, ?_, by simp, ?_, h A hA⟩
  · intro x _
    rw [fderiv_const_add, A.fderiv]
  · have hb : ∀ x : ball (0 : E) 1, ‖x.val‖ ≤ 1 := fun x ↦
      (mem_ball_zero_iff.mp x.property).le
    exact (UniformlySmooth.constants (E := ℝ) hb).add (UniformlySmooth.linear A)

/-- For a sequence of projections the limit is not assumed smooth.
One compact set works for all derivative orders. -/
example {d : ℕ} (G : FrameFamily ℕ (ball (0 : ℝ × ℝ) 2) d)
    {p : ℕ → (ℝ × ℝ) → ℝ} {q : (ℝ × ℝ) → ℝ}
    (hc : ∀ j, Continuous (p j)) (hp : G.Along p) (ht : TendstoUniformly p q atTop) :
    ContDiffAt ℝ ∞ q 0 ∧ ∀ k : ℕ,
      TendstoUniformlyOn (fun j ↦ iteratedFDeriv ℝ k (p j))
        (iteratedFDeriv ℝ k q) atTop (closedBall 0 1) := by
  obtain ⟨hs, hl⟩ := G.smooth_limit isOpen_ball (fun j ↦ (hc j).continuousOn) hp
    (ht.tendstoUniformlyOn)
  exact ⟨hs.contDiffAt (ball_mem_nhds _ zero_lt_two),
    hl _ (isCompact_closedBall _ _) (closedBall_subset_ball one_lt_two)⟩

end SpanningLines
