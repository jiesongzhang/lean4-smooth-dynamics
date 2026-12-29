import PesinBridge.LabelRateTest
import PesinBridge.LabelRateCompact
import PesinBridge.WindowMajorant
import PesinBridge.WindowDimension

/-!
# From backward tracking to a finite prediction of the entropy loss

Suppose that when the present base atom is known, observations of the
graph at time -j to precision exp(-cj) separate distinct lifted fast
leaves in the limit on compact blocks. The error made by predicting a
finite next label can then be bounded uniformly on a large compact set.
Outside that set we use a small constant weight.
-/

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal Topology
open SmoothDynamics.ConditionalTower SmoothDynamics.ConditionalPlaques
open SmoothDynamics.ConditionalTransport

namespace InvariantGraphs

variable {X Z B : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [MetricSpace Z]
    [mB : MeasurableSpace B] [StandardBorelSpace B]
    {μ : Measure X} [IsProbabilityMeasure μ] {a : X → ℕ → Bool}
    {b : X → B} {f : X ≃ X} {F : Z ≃ Z} {φ : X → Z} {c τ D : ℝ}

/-- A purely metric condition on the graph and the base label.
A measurable integer controls the constants of the blocks. -/
def WindowTracking (μ : Measure X) (f : X ≃ X) (F : Z ≃ Z) (τ : ℝ)
    (φ : X → Z) (a : X → ℕ → Bool) (c : ℝ) : Prop :=
  ∃ (G : X → ℕ) (U : Set X), Measurable G ∧ (∀ᵐ x ∂μ, x ∈ U) ∧
    ∀ (J : ℕ) (x y : ℕ → X) (j : ℕ → ℕ) (p q : X),
      Tendsto j atTop atTop → Tendsto x atTop (𝓝 p) → Tendsto y atTop (𝓝 q) →
      (∀ n, x n ∈ U ∧ G (x n) ≤ J ∧ a (x n) = a (y n) ∧
        dist (φ (f.symm^[j n] (x n))) (φ (f.symm^[j n] (y n))) ≤
          2 * Real.exp (-c * (j n : ℝ))) → φ q ∈ FastLeaf F τ (φ p)

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem uniform_prediction {G : X → ℕ} {U K : Set X}
    {Q : X → ℝ} {ε : ℝ} (he : 0 < ε)
    (ht : ∀ (J : ℕ) (x y : ℕ → X) (j : ℕ → ℕ) (p q : X),
      Tendsto j atTop atTop → Tendsto x atTop (𝓝 p) → Tendsto y atTop (𝓝 q) →
      (∀ n, x n ∈ U ∧ G (x n) ≤ J ∧ a (x n) = a (y n) ∧
        dist (φ (f.symm^[j n] (x n))) (φ (f.symm^[j n] (y n))) ≤
          2 * Real.exp (-c * (j n : ℝ))) → φ q ∈ FastLeaf F τ (φ p))
    (hk : IsCompact K) (hu : K ⊆ U) (hg : ContinuousOn G K) (ha : ContinuousOn a K)
    (hq : ContinuousOn Q K)
    (hs : ∀ x ∈ K, ∀ y ∈ K, a x = a y → φ y ∈ FastLeaf F τ (φ x) → Q x = Q y) :
    ∀ᶠ j : ℕ in atTop, ∀ x ∈ K, ∀ y ∈ K, a x = a y →
      dist (φ (f.symm^[j] x)) (φ (f.symm^[j] y)) ≤ 2 * Real.exp (-c * j) →
      Q x ≤ Q y + ε := by
  obtain ⟨J, hJ⟩ := (hk.image_of_continuousOn hg).bddAbove
  by_contra! h
  obtain ⟨j, hj, hw⟩ := extraction_forall_of_frequently (fun _ => h)
  choose x hx y hy hxy hd hbad using hw
  obtain ⟨⟨p,q⟩, hpq, l, hl, hl'⟩ := (hk.prod hk).tendsto_subseq
    (x := fun n => (x n, y n)) (fun n => ⟨hx n, hy n⟩)
  have hxlim : Tendsto (x ∘ l) atTop (𝓝 p) := (continuous_fst.tendsto _).comp hl'
  have hylim : Tendsto (y ∘ l) atTop (𝓝 q) := (continuous_snd.tendsto _).comp hl'
  have hp : Tendsto (x ∘ l) atTop (𝓝[K] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxlim, .of_forall fun n => hx _⟩
  have hq' : Tendsto (y ∘ l) atTop (𝓝[K] q) :=
    tendsto_nhdsWithin_iff.mpr ⟨hylim, .of_forall fun n => hy _⟩
  have hleaf := ht J (x ∘ l) (y ∘ l) (j ∘ l) p q (hj.comp hl).tendsto_atTop
    hxlim hylim (fun n => ⟨hu (hx _), hJ ⟨_, hx _, rfl⟩, hxy _, hd _⟩)
  have ha' : a p = a q := tendsto_nhds_unique
    (((ha p hpq.1).tendsto.comp hp).congr (fun n => hxy (l n)))
    ((ha q hpq.2).tendsto.comp hq')
  have heq := hs p hpq.1 q hpq.2 ha' hleaf
  have hlq : Q q + ε ≤ Q p := le_of_tendsto_of_tendsto'
    (((hq q hpq.2).tendsto.comp hq').add_const ε)
    ((hq p hpq.1).tendsto.comp hp) (fun n => (hbad (l n)).le)
  linarith

private theorem prediction_to_test {n : ℕ} {L : (ℕ → Bool) → Fin n}
    {Q : X → Fin n → ℝ} {K : Set X} {θ ε : ℝ} {W : X → ℝ}
    (hf : MeasurePreserving f μ μ) (ha : Measurable a)
    (hL : Measurable L) (hθ : 0 < θ) (hε : 0 < ε)
    (hQ : ∀ y i, 0 ≤ Q y i) (hsum : ∀ y, ∑ i, Q y i = 1)
    (hW : Measurable W) (hint : Integrable W μ)
    (hout : ∀ y ∉ K, Real.exp (W y) ≤ θ)
    (hin : ∀ y ∈ K, Real.exp (W y) * (law μ a y).real
      {z | L (a (f z)) = L (a (f y))} ≤ Q y (L (a (f y))))
    (hpos : ∀ y ∈ K, 0 < (law μ a y).real {z | L (a (f z)) = L (a (f y))})
    (hD : D < (∫ x, W x ∂μ) - Real.log (1 + θ + (Fintype.card (Fin n) : ℝ) * ε))
    (hosc : ∀ᶠ j : ℕ in atTop, ∀ x ∈ K, ∀ y ∈ K, a x = a y →
      dist (φ (f.symm^[j] x)) (φ (f.symm^[j] y)) ≤ 2 * Real.exp (-c * j) →
      ∀ i, Q x i ≤ Q y i + ε) : LocalLossTest μ f a φ c D := by
  let C := 1 + θ + (Fintype.card (Fin n) : ℝ) * ε
  have hC : 0 < C := by unfold C; positivity
  let g := L ∘ a ∘ f
  have hg : Measurable g := hL.comp (ha.comp hf.measurable)
  refine ⟨fun y => W y - Real.log C, hW.sub measurable_const,
    hint.sub (integrable_const _), ?_, ?_⟩
  · rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
    exact hD.le
  filter_upwards [hosc] with j hj z
  filter_upwards [ae_map_law (hf.iterate j) ha] with x hx
  let S := {v | φ (f.symm^[j] v) ∈ closedBall z (Real.exp (-c * j))}
  have hosc' : ∀ y ∈ S ∩ K, ∀ v ∈ S ∩ K, a y = a v → ∀ i, Q y i ≤ Q v i + ε := by
    intro y hy v hv hyv
    apply hj y hy.2 v hv.2 hyv
    rw [two_mul]
    exact (dist_triangle_right _ _ z).trans
      (add_le_add (mem_closedBall.mp hy.1) (mem_closedBall.mp hv.1))
  obtain ⟨u, hu, hui⟩ := exists_windowMajorant (x := f^[j] x) hg hθ hε hQ hsum hout hin hpos hosc'
  refine ⟨fun s => (ENNReal.ofReal C)⁻¹ * u (L s), ?_, ?_⟩
  · intro y hy he
    have hf' : Function.LeftInverse (⇑f.symm) (⇑f) := f.symm_apply_apply
    have hmem : f^[j] y ∈ S := by
      change φ (f.symm^[j] (f^[j] y)) ∈ closedBall z (Real.exp (-c * j))
      rwa [hf'.iterate j y]
    rw [Function.iterate_succ_apply', Real.exp_sub, Real.exp_log hC,
      ENNReal.ofReal_div_of_pos hC, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_right (hu _ hmem he) _
  · have hmeas : Measurable (fun y => u (g y)) := (measurable_of_countable u).comp hg
    rw [← hx, lintegral_map hmeas (hf.iterate j).measurable] at hui
    simp_rw [Function.iterate_succ_apply']
    have mm : Measurable fun y => u (L (a (f (f^[j] y)))) := hmeas.comp (hf.iterate j).measurable
    rw [lintegral_const_mul _ mm]
    exact (mul_le_mul_right hui _).trans_eq (ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top)

/-- A finite observation of the next base label suffices to recover
every strict lower bound for the one-step entropy difference. -/
theorem WindowTracking.loss_test (ht : WindowTracking μ f F τ φ a c)
    (h : FastRefinement μ f F τ φ a b)
    (he : Ergodic f μ) (hφ : Function.Semiconj φ f F)
    (ha : Measurable a) (hi : MeasurableSpace.pi.comap a ≤ (MeasurableSpace.pi.comap a).comap f)
    (hgen : NameGenerates μ f a) (hfin : FiniteStep μ f a)
    (hD : D < stepRate μ f a - stepRate μ f b) : LocalLossTest μ f a φ c D := by
  obtain ⟨G, U, hG, hU, ht⟩ := ht
  obtain ⟨Z', hZ, hz⟩ := h.atoms
  obtain ⟨n, L, hL, hint, hmean, hp, hq⟩ :=
    h.exists_loss_test he hφ ha hi hgen hfin hD
  let g := L ∘ a ∘ f
  have hg : Measurable g := hL.comp (ha.comp he.toMeasurePreserving.measurable)
  let P := fun x i => (law μ a x).real {y | g y = i}
  let Q := fun x i => (law μ b x).real {y | g y = i}
  let R := fun x => Real.log (Q x (g x)) - Real.log (P x (g x))
  have hQ : Measurable Q := Measurable.of_eval fun i =>
    ((measurable_condExpKernel (m := mB.comap b) (μ := μ)
      (measurableSet_eq_fun hg (measurable_const (a := i)))).mono
        h.meas.comap_le le_rfl).ennreal_toReal
  have hR : Measurable R := ((measurable_weight μ h.meas hg).ennreal_toReal.log).sub
    (measurable_weight μ ha hg).ennreal_toReal.log
  let V := {x | x ∈ U ∧ x ∈ Z' ∧ 0 < P x (g x) ∧ 0 < Q x (g x)}
  have hv : ∀ᵐ x ∂μ, x ∈ V := hU.and (hZ.and (hp.and hq))
  obtain ⟨θ, ε, hθ, hε, K, hK, hk, hcont, hc, W, hm, hw, hin, hout, hr⟩ :=
    exists_compact_loss_test hQ hR hint hmean hv (hG.prodMk ha)
  have hsum (y : X) : ∑ i, Q y i = 1 := by
    have h' := sum_measureReal_preimage_singleton (μ := law μ b y)
      (f := g) Finset.univ (fun i _ => hg (measurableSet_singleton i))
    rw [Finset.coe_univ, preimage_univ, probReal_univ] at h'
    exact h'
  refine prediction_to_test he.toMeasurePreserving ha hL hθ hε
    (fun _ _ => measureReal_nonneg) hsum hm hw hout ?_ (fun y hy => (hk hy).2.2.1) hr ?_
  · intro y hy
    change Real.exp (W y) * P y (g y) ≤ Q y (g y)
    have h₁ := (hk hy).2.2.1
    have h₂ := (hk hy).2.2.2
    rw [hin y hy]
    unfold R
    rw [Real.exp_sub, Real.exp_log h₂, Real.exp_log h₁, div_mul_cancel₀ _ h₁.ne']
  have hpred (i : Fin n) := uniform_prediction (Q := fun x => Q x i)
    hε ht hK (fun _ hx => (hk hx).1) hc.fst hc.snd
    ((continuous_apply i).comp_continuousOn hcont) (by
      intro x hx y hy hxy hleaf
      have heq := (hz x (hk hx).2.1 y (hk hy).2.1).mpr ⟨hxy.symm, hleaf⟩
      unfold Q
      rw [law_eq_of_label_eq (μ := μ) heq])
  filter_upwards [eventually_all.mpr hpred] with j hj x hx y hy hxy hd i
  exact hj i x hx y hy hxy hd

end InvariantGraphs
