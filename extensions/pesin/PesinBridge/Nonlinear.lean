import PesinBridge.Orbit
import PesinBridge.Center
import PesinBridge.Lift
import PesinBridge.Blocks
import RenormalisationCLT.Pesin.Charts.TemperedExtensions

/-!
# An orbitwise fast manifold theorem from local data

Only local representatives on a fixed closed ball are inputs. A tempered
radius absorbs the Hölder constants, giving global extensions with small
Lipschitz errors. The resulting immersion uses the original Hölder exponent.
-/

open Filter Metric Set Manifold Bundle
open scoped NNReal ContDiff Manifold
open RenormalisationCLT.PesinCore RenormalisationCLT.PesinCore.DominatedSystem
open RenormalisationCLT.PesinUnstable RenormalisationCLT.PesinCharts

namespace SmoothDynamics.Pesin

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  {M : Type*} [MetricSpace M] {β a b τ ε : ℝ}



/-- Raw chart estimates, before choosing a cutoff function or an invariant graph. -/
structure LocalSteps (T : M ≃ M) (L : ℤ → (U × S) ≃L[ℝ] (U × S))
    (Φ : ℤ → OpenPartialHomeomorph (U × S) M) (β ε : ℝ) where
  f : ℤ → (U × S) → (U × S)
  K : ℤ → ℝ
  B : ℝ
  s : ℝ
  G : ℝ≥0
  B_pos : 0 < B
  s_pos : 0 < s
  K_one : ∀ i, 1 ≤ K i
  next : ∀ i, K (i + 1) ≤ Real.exp ε * K i
  prev : ∀ i, K (i - 1) ≤ Real.exp ε * K i
  inv_bound : ∀ i, ‖(L i).symm.toContinuousLinearMap‖₊ ≤ G
  dom : ∀ i, closedBall 0 s ⊆ (Φ i).source
  radial : ∀ i, ∀ p ∈ closedBall (0 : (U × S)) s,
    dist (Φ i 0) (Φ i p) ≤ B * K i * ‖p‖ ∧ ‖p‖ ≤ B * K i * dist (Φ i 0) (Φ i p)
  step : ∀ i, ∀ p ∈ closedBall (0 : (U × S)) s,
    f i p ∈ (Φ (i + 1)).source ∧ T (Φ i p) = Φ (i + 1) (f i p)
  zero : ∀ i, f i 0 = 0
  linear : ∀ i, HasFDerivAt (f i) (L i).toContinuousLinearMap 0
  c1 : ∀ i, ∀ p ∈ closedBall (0 : (U × S)) s, ContDiffAt ℝ 1 (f i) p
  holder : ∀ i, ∀ p ∈ closedBall (0 : (U × S)) s, ∀ q ∈ closedBall (0 : (U × S)) s,
    ‖fderiv ℝ (f i) p - fderiv ℝ (f i) q‖ ≤ B * K i * ‖p - q‖ ^ β

variable {L : ℤ → (U × S) ≃L[ℝ] (U × S)} {Φ : ℤ → OpenPartialHomeomorph (U × S) M} {T : M ≃ M}

private theorem LocalSteps.past (C : LocalSteps (U := U) (S := S) T L Φ β ε) {η : ℝ} (he : ε ≤ η) (i : ℕ) :
    C.B * C.K (-(i : ℤ)) ≤ C.B * C.K 0 * Real.exp (η * i) := by
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ C.B_pos.le
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ, Nat.cast_succ, neg_add, ← sub_eq_add_neg, mul_add, mul_one, Real.exp_add]
    refine (C.prev _).trans ?_
    have h := mul_le_mul (Real.exp_le_exp.mpr he) ih
      (zero_le_one.trans (C.K_one _)) (Real.exp_pos _).le
    exact h.trans_eq (by ring)

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [hR : IsRiemannianManifold I M]
  {F : RenormalisationCLT.Pesin.C1PlusHolderDiffeo I M β}

set_option maxHeartbeats 1400000 in
include hR in
/-- A single immersion works for a closed interval of thresholds in the
gap. The same parametrization and the same horizontal inverse coordinates
give the leaf estimates at every threshold in the interval. -/
theorem LocalSteps.fast_manifold_interval {υ : ℝ}
    (C : LocalSteps (U := U) (S := S) F.toHomeomorph.toEquiv L Φ β ε)
    (hu : ∀ (i : ℤ) (u : U), (L i (u, 0)).2 = 0 ∧ Real.exp a * ‖u‖ ≤ ‖(L i (u, 0)).1‖)
    (hs : ∀ (i : ℤ) (s : S), (L i (0, s)).1 = 0 ∧ ‖(L i (0, s)).2‖ ≤ Real.exp b * ‖s‖)
    (he : 0 ≤ ε) (ht : 2 * (ε / (β / 2)) ≤ τ)
    (horder : τ ≤ υ) (hlo : b < τ - ε / (β / 2)) (hhi : υ + ε / (β / 2) < a)
    (haff : ∀ i, ∃ (c x : M) (J : (U × S) ≃L[ℝ] E), Φ i = Charts.affineChart I c x J) :
    ∃ P : U → M, P 0 = Φ 0 0 ∧
      (∀ t ∈ Icc τ υ, range P = FastLeaves.leaf F.toHomeomorph.toEquiv t (Φ 0 0) ∧
        LeafControl F.toHomeomorph.toEquiv t P (fun z => ((Φ 0).symm z).1)) ∧
      Function.Injective P ∧ RenormalisationCLT.Pesin.IsC1PlusHolder 𝓘(ℝ, U) I β P ∧
      (∀ u, Function.Injective (mfderiv 𝓘(ℝ, U) I P u)) ∧
      ∀ (c x : M) (J : (U × S) ≃L[ℝ] E), Φ 0 = Charts.affineChart I c x J →
        x ∈ (extChartAt I c).source → ∀ u : U,
        (trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ (P 0)
          (mfderiv 𝓘(ℝ, U) I P 0 u) = J (u, 0) := by
  let : ProperSpace U := FiniteDimensional.proper ℝ _
  let : ProperSpace S := FiniteDimensional.proper ℝ _
  let η := ε / (β / 2)
  have hβ := F.β_pos
  have hη : 0 ≤ η := div_nonneg he (by positivity)
  have hη' : ε ≤ η := le_div_self he (by linarith) (by linarith [F.β_le_one])
  -- Adding half the interval length to the margin around its midpoint
  -- places the two rates beyond both endpoints.
  have hmlo : b < (τ + υ) / 2 - (η + (υ - τ) / 2) := by
    change b < τ - η at hlo
    linarith
  have hmhi : (τ + υ) / 2 + (η + (υ - τ) / 2) < a := by
    change υ + η < a at hhi
    linarith
  obtain ⟨d, hd, hmargin⟩ := exists_margin (U := U) (S := S) hmlo hmhi (by linarith)
  let δ := d / 2
  have hd' : 0 < δ := by dsimp [δ]; positivity
  let Z : ℤ ≃ᵐ ℤ := ⟨Equiv.addRight 1, measurable_of_countable _, measurable_of_countable _⟩
  obtain ⟨ρ, _, hr, htime, g, hg⟩ := exists_tempered_smooth_extensions
    (R := (univ : Set ℤ)) Z (measurable_of_countable C.K) C.K_one (σ := ε)
    C.next C.prev hβ F.β_le_one C.s_pos C.B_pos.le hd' (fun i => L i) (fun i => C.f i)
    C.G (fun i => C.inv_bound i) (fun i => C.zero i) (fun i => C.linear i)
    (fun i => C.c1 i) (fun i => C.holder i)
  let G (i : ℤ) := g ⟨i, mem_univ i⟩
  let h (i : ℤ) (p : (U × S)) := G i p - L i p
  have gl (i : ℤ) : LipschitzWith δ.toNNReal (h i) :=
    (hg ⟨i, mem_univ i⟩).2.2.2.2.2.2.1
  have gz (i : ℤ) : h i 0 = 0 := by
    have e : G i 0 = 0 := (hg ⟨i, mem_univ i⟩).2.2.2.1
    dsimp only [h]
    rw [e, map_zero, sub_zero]
  obtain ⟨D, ha, hb, hδ, heq, hF⟩ := system_of_blocks L hu hs h gl gz
  obtain ⟨r₀, r, hrlo, hrhi, hθ⟩ := hmargin D ha hb (by
    rw [hδ, Real.coe_toNNReal _ hd'.le]; dsimp [δ]; linarith)
  have hr₀ : r₀.γ ≤ τ - η := by linarith
  have hr' : υ < r.γ - η := by linarith
  have hext (i : ℤ) (p : (U × S)) (hp : ‖p‖ ≤ ρ i) : D.F i p = C.f i p := by
    rw [hF]
    dsimp only [h]
    rw [add_comm, sub_add_cancel]
    exact (hg ⟨i, mem_univ i⟩).1 p (mem_closedBall_zero_iff.mpr hp)
  let R (k : ℕ) := ρ (-(k : ℤ))
  have hs' (i : ℕ) (p : (U × S)) (hp : ‖p‖ < R i) : p ∈ closedBall (0 : (U × S)) C.s :=
    mem_closedBall_zero_iff.mpr (hp.le.trans (((hr _).2.1.trans (min_le_right _ _)).trans
      (half_le_self C.s_pos.le)))
  have dom (i : ℕ) : ball 0 (R i) ⊆ (Φ (-(i : ℤ))).source :=
    fun p hp => C.dom _ (hs' i p (mem_ball_zero_iff.mp hp))
  have time (i : ℕ) : Real.exp (-η) * R i ≤ R (i + 1) := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    have hm : ρ (-((i : ℤ) + 1) + 1) ≤ Real.exp η * ρ (-((i : ℤ) + 1)) :=
      (htime (-((i : ℤ) + 1))).2
    rw [show -((i : ℤ) + 1) + 1 = -(i : ℤ) by ring] at hm
    simpa only [R, Nat.cast_succ] using hm
  have charts (t : ℝ) (hq : t ∈ Icc τ υ) :
      Nonempty (FastCharts r₀ r F.toHomeomorph.toEquiv (fun j => Φ j) R t) := by
    exact charts_of_radial_bounds (I := I) (T := F.toHomeomorph.toEquiv) r₀ r Φ R hη
      (mul_pos C.B_pos (zero_lt_one.trans_le (C.K_one 0))) (ht.trans hq.1)
      (hr₀.trans (sub_le_sub_right hq.1 η)) (hq.2.trans_lt hr') (hr _).1 time dom
      (fun i p hp => by
        obtain ⟨h₁, h₂⟩ := C.radial _ p (hs' i p hp)
        exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (C.past hη' i) (norm_nonneg _)),
          h₂.trans (mul_le_mul_of_nonneg_right (C.past hη' i) dist_nonneg)⟩)
      (fun i p hp => by
        have hh := C.step (-((i + 1 : ℕ) : ℤ)) p (hs' (i + 1) p hp)
        have hp' : ‖p‖ ≤ ρ (-((i : ℤ) + 1)) := by simpa only [R, Nat.cast_succ] using hp.le
        rw [hext (-((i : ℤ) + 1)) p hp']
        rw [Nat.cast_succ, show -((i : ℤ) + 1) + 1 = -(i : ℤ) by ring] at hh
        exact hh)
  obtain ⟨D'⟩ := charts τ (left_mem_Icc.mpr horder)
  have gc (i : ℤ) : ContDiff ℝ 1 (G i : (U × S) → (U × S)) := (hg ⟨i, mem_univ i⟩).2.1
  have hc : ∀ i, ContDiff ℝ 1 (D.h i) := by
    rw [heq]
    exact fun i => (gc i).sub (L i).contDiff
  let H₀ := (1 + 8 * (bumpC1 (U × S) + bumpC2 (U × S)) * (2 : ℝ) ^ β) * C.B
  have hH₀ : 0 ≤ H₀ := by
    have := bumpC1_nonneg (U × S)
    have := bumpC2_nonneg (U × S)
    have := C.B_pos
    dsimp [H₀]
    positivity
  have deriv (i : ℤ) (v : U × S) :
      fderiv ℝ (D.h i) v = fderiv ℝ (G i) v - (L i).toContinuousLinearMap := by
    rw [heq]
    exact (((gc i).differentiable one_ne_zero v).hasFDerivAt.sub (L i).hasFDerivAt).fderiv
  have hz (i : ℤ) : fderiv ℝ (D.h i) 0 = 0 := by
    have hG : fderiv ℝ (G i) 0 = (L i).toContinuousLinearMap := (hg ⟨i, mem_univ i⟩).2.2.2.2.1
    rw [deriv, hG, sub_self]
  have hD (i : ℤ) (p q : (U × S)) :
      ‖fderiv ℝ (D.h i) p - fderiv ℝ (D.h i) q‖ ≤ H₀ * C.K i * ‖p - q‖ ^ β := by
    rw [deriv, deriv, sub_sub_sub_cancel_right]
    dsimp [H₀]
    rw [mul_assoc _ C.B]
    exact (hg ⟨i, mem_univ i⟩).2.2.2.2.2.2.2.2.2 p q
  have hgap : Real.exp ε * D.theta < D.lam ^ β := by
    have ht' : η ≤ r.γ := by
      change 2 * η ≤ τ at ht
      linarith
    have hε : ε ≤ r.γ * β := by
      have h := (div_le_iff₀ (by positivity : 0 < β / 2)).mp ht'
      linarith
    apply lt_of_lt_of_le (mul_lt_of_lt_one_right (Real.exp_pos ε) hθ)
    exact (Real.exp_le_exp.mpr hε).trans (by
      rw [Real.exp_mul]
      exact Real.rpow_le_rpow (Real.exp_pos _).le (exp_le_lam r) hβ.le)
  obtain ⟨h0, _, hinj, hC1, hImm⟩ := D'.immersion (F := F) hc hθ (A := fun i => H₀ * C.K i)
    (fun i => mul_nonneg hH₀ (zero_le_one.trans (C.K_one i))) (Real.exp_pos ε).le
    (fun i => (mul_le_mul_of_nonneg_left (C.prev i) hH₀).trans_eq (by ring))
    hD hgap (by
      intro k
      obtain ⟨c, x, J, hJ⟩ := haff (-(k : ℤ))
      exact ⟨c, x, J, by rw [hJ], by rw [← hJ]; exact dom k⟩)
  refine ⟨_, h0, ?_, hinj, hC1, hImm, ?_⟩
  · intro t hq
    obtain ⟨Ct⟩ := charts t hq
    refine ⟨Ct.range_eq_leaf, Ct.control _ ?_⟩
    intro p hp
    have hmem : p ∈ (Φ 0).source := by simpa using dom 0 (mem_ball_zero_iff.mpr hp)
    exact congrArg Prod.fst ((Φ 0).left_inv hmem)
  · intro c x J hJ hx u
    exact D'.center_tangent hc hθ hz (J := J) (by rw [hJ]) hx u

include hR in
/-- A nonuniform fast leaf at a prescribed intermediate rate. Only
single-step bounds are assumed, including at the slower expanding block.
The same parametrization carries the local inverse estimate and the
tangent identification in every affine presentation of its chart. -/
theorem LocalSteps.fast_manifold_control
    (C : LocalSteps (U := U) (S := S) F.toHomeomorph.toEquiv L Φ β ε)
    (hu : ∀ (i : ℤ) (u : U), (L i (u, 0)).2 = 0 ∧ Real.exp a * ‖u‖ ≤ ‖(L i (u, 0)).1‖)
    (hs : ∀ (i : ℤ) (s : S), (L i (0, s)).1 = 0 ∧ ‖(L i (0, s)).2‖ ≤ Real.exp b * ‖s‖)
    (he : 0 ≤ ε) (ht : 2 * (ε / (β / 2)) ≤ τ)
    (hlo : b < τ - ε / (β / 2)) (hhi : τ + ε / (β / 2) < a)
    (haff : ∀ i, ∃ (c x : M) (J : (U × S) ≃L[ℝ] E), Φ i = Charts.affineChart I c x J) :
    ∃ P : U → M, P 0 = Φ 0 0 ∧ range P = FastLeaves.leaf F.toHomeomorph.toEquiv τ (Φ 0 0) ∧
      Function.Injective P ∧ RenormalisationCLT.Pesin.IsC1PlusHolder 𝓘(ℝ, U) I β P ∧
      (∀ u, Function.Injective (mfderiv 𝓘(ℝ, U) I P u)) ∧
      LeafControl F.toHomeomorph.toEquiv τ P (fun z => ((Φ 0).symm z).1) ∧
      ∀ (c x : M) (J : (U × S) ≃L[ℝ] E), Φ 0 = Charts.affineChart I c x J →
        x ∈ (extChartAt I c).source → ∀ u : U,
        (trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ (P 0)
          (mfderiv 𝓘(ℝ, U) I P 0 u) = J (u, 0) := by
  obtain ⟨P, h0, hI, hinj, hC1, hImm, htan⟩ :=
    C.fast_manifold_interval (F := F) hu hs he ht le_rfl hlo hhi haff
  obtain ⟨hrange, hcontrol⟩ := hI τ ⟨le_rfl, le_rfl⟩
  exact ⟨P, h0, hrange, hinj, hC1, hImm, hcontrol, htan⟩

include hR in
/-- A nonuniform fast leaf at a prescribed intermediate rate. Only
single-step bounds are assumed, including at the slower expanding block. -/
theorem LocalSteps.fast_manifold (C : LocalSteps (U := U) (S := S) F.toHomeomorph.toEquiv L Φ β ε)
    (hu : ∀ (i : ℤ) (u : U), (L i (u, 0)).2 = 0 ∧ Real.exp a * ‖u‖ ≤ ‖(L i (u, 0)).1‖)
    (hs : ∀ (i : ℤ) (s : S), (L i (0, s)).1 = 0 ∧ ‖(L i (0, s)).2‖ ≤ Real.exp b * ‖s‖)
    (he : 0 ≤ ε) (ht : 2 * (ε / (β / 2)) ≤ τ)
    (hlo : b < τ - ε / (β / 2)) (hhi : τ + ε / (β / 2) < a)
    (haff : ∀ i, ∃ (c x : M) (J : (U × S) ≃L[ℝ] E), Φ i = Charts.affineChart I c x J) :
    ∃ P : U → M, P 0 = Φ 0 0 ∧ range P = FastLeaves.leaf F.toHomeomorph.toEquiv τ (Φ 0 0) ∧
      Function.Injective P ∧ RenormalisationCLT.Pesin.IsC1PlusHolder 𝓘(ℝ, U) I β P ∧
      ∀ u, Function.Injective (mfderiv 𝓘(ℝ, U) I P u) := by
  obtain ⟨P, h0, hrange, hinj, hC1, hImm, _, _⟩ :=
    C.fast_manifold_control (F := F) hu hs he ht hlo hhi haff
  exact ⟨P, h0, hrange, hinj, hC1, hImm⟩

end SmoothDynamics.Pesin
