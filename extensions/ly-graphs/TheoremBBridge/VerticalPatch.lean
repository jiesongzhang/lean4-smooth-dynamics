import TheoremBBridge.VerticalDensity
import PesinBridge.DOscillationAE

/-!
# A local center-unstable patch without measure assumptions

The chart has a Lipschitz inverse and lies on one small backward tube.
The one-step multiplier of the lifted line is allowed to have either
sign. No measure support, absolute continuity of the parameterization,
or typicality of the chart points is part of the geometric input.
-/

open Filter MeasureTheory Set InvariantGraphs InvariantGraphs.CenterArc
open scoped NNReal MeasureTheory ContDiff

namespace LedrappierYoung.Vertical

noncomputable section

/-- Geometric input for the planar obstruction, in a specified region. -/
structure LocalPatch {X Z : Type} [MetricSpace X] [MeasurableSpace X] [MetricSpace Z]
    (f : X ≃ X) (arc : X → ℝ → X) (line : X → Z) (v : X → ℝ)
    (region : Set X) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  F : V → V
  proj : V → X
  e : X → V
  d : X → ℝ
  inv : InvariantLine F proj f e d
  meas : Measurable d
  expansion : ∀ x, |d x| = v x
  z : V →L[ℝ] ℝ
  D : ℝ
  displacement : ∀ q, |z (F q) - z q| ≤ D
  K : ℝ
  nonneg : 0 ≤ K
  cone : ∀ x, 1 ≤ K * |z (e x)|
  g : ℝ → ℝ → ℝ
  W : Set (ℝ × ℝ)
  chart : ℝ × ℝ → X
  measurable : Measurable chart
  metric : ∃ L : ℝ≥0, ∀ p ∈ W, ∀ q ∈ W, dist p q ≤ L * dist (chart p) (chart q)
  contained : ∀ p ∈ W, chart p ∈ region
  P : Flow g W
  arcs : ∀ y ∈ P.A, ∃ γ : ℝ → V, ContDiff ℝ 1 γ ∧ Tangent proj e γ 0 P.T ∧
    ∀ t ∈ Icc 0 P.T, proj (γ t) = chart (t,P.flow y t)
  H : ℝ
  hH : 0 ≤ H
  graphs : ∀ t y u : ℝ, (t,y) ∈ W → (t,u) ∈ W →
    Nonempty (Graphs arc line chart g H t y u)

namespace LocalPatch

variable {X Z : Type} [MetricSpace X] [MeasurableSpace X] [MetricSpace Z]
    {f : X ≃ X} {arc : X → ℝ → X} {line : X → Z} {v : X → ℝ}
    {region G : Set X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : LocalPatch f arc line v region V)

theorem pos_eq : positiveSet f B.d = positiveSet f v := by
  have he (x : X) : jac f B.d x = jac f v x := by
    funext n
    apply Finset.prod_congr rfl
    intro i _
    rw [B.expansion, abs_of_nonneg (show 0 ≤ v (f^[i] x) from
      (abs_nonneg _).trans_eq (B.expansion _))]
  exact Set.ext fun x => by simp only [positiveSet, mem_ofPred_eq, he]

variable [BorelSpace X] {μ : Measure X}

theorem ae_chart {S : Set X} (hs : (μH[2] : Measure X) (region \ S) = 0) :
    ∀ᵐ p ∂volume, p ∈ B.W → B.chart p ∈ S := by
  obtain ⟨L, hL⟩ := B.metric
  have hinj : InjOn B.chart B.W := by
    intro p hp q hq he
    apply dist_eq_zero.mp
    refine le_antisymm ?_ dist_nonneg
    simpa only [he, dist_self, mul_zero] using hL p hp q hq
  let e := Function.invFunOn B.chart B.W
  have hel : LeftInvOn e B.chart B.W := hinj.leftInvOn_invFunOn
  have hlip : LipschitzOnWith L e (B.chart '' B.W) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [hel hp, hel hq]
    exact hL _ hp _ hq
  have hi := (hlip.mono (inter_subset_left (s := B.chart '' B.W) (t := region \ S)))
    |>.hausdorffMeasure_image_le (show 0 ≤ (2:ℝ) by norm_num)
  rw [hausdorffMeasure_prod_real, measure_mono_null inter_subset_right hs, mul_zero] at hi
  refine ae_iff.mpr (measure_mono_null ?_ (le_bot_iff.mp hi))
  intro p hp
  obtain ⟨hw, hn⟩ := not_imp.mp hp
  exact ⟨_, ⟨mem_image_of_mem _ hw, B.contained p hw, hn⟩, hel hw⟩

/-- Both measure requirements in the oscillation argument follow from
the local area and support properties of the surrounding tube. -/
def patch (hs : (μH[2] : Measure X) (region \ positiveSet f v) = 0)
    (hsup : region ⊆ (μ.restrict G).support) :
    CenterArc.Patch μ f arc line G V where
  F := B.F
  proj := B.proj
  e := B.e
  d := B.d
  inv := B.inv
  meas := B.meas
  z := B.z
  D := B.D
  displacement := B.displacement
  K := B.K
  nonneg := B.nonneg
  cone := B.cone
  g := B.g
  W := B.W
  chart := B.chart
  P := B.P
  typical := ⟨B.measurable, B.ae_chart (by rw [B.pos_eq]; exact hs), B.arcs⟩
  H := B.H
  hH := B.hH
  graphs := B.graphs
  support := fun p hp => hsup (B.contained p hp)

end LocalPatch

end
end LedrappierYoung.Vertical
