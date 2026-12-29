import PesinBridge.CChoose
import PesinBridge.CInnerPositive
import PesinBridge.CLengthUpper
import PesinBridge.CGapsLower
import PesinBridge.CPointwise

/-!
# Theorem C. Oscillation exponents of a continuous invariant section

The base cut is the same one that realizes the entropy loss and the
rigidity alternative. The largest base exponent A and the selected
rate γ are produced from the actual derivative spectra. The oscillation
is taken in intrinsic balls on the base fast leaf, with distances upstairs
measured in the ambient Riemannian metric.
-/
open MeasureTheory
open scoped MeasureTheory
open Filter Topology Set Bundle Manifold Module
open scoped ContDiff Manifold NNReal
open SmoothDynamics SmoothDynamics.Pesin SmoothDynamics.Frame SmoothDynamics.QuotientFlags
open RenormalisationCLT.Pesin

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
  {α β : ℝ} {proj : N → M} {φ : M → N}

variable [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [ConnectedSpace N]
  [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]

variable {a : ℝ}

/-- Conclusions at positive loss. The last two fields give the two
sufficient hypotheses for strict positivity. -/
def OscillationConclusion (d k : ℕ) {N M : Type}
    [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
    [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] (f : M ≃ M) (F : N ≃ N) (μ : Measure M)
    (proj : N → M) (φ : M → N) (τ a b A γ : ℝ) : Prop :=
  a ≤ A ∧ (∀ᵐ x ∂μ, IsGreatest (exponentsAt I(k) f x) A) ∧
  0 ≤ γ ∧ γ ≤ b ∧ (γ = 0 ∨ ∀ᵐ x ∂μ, γ ∈ verticalRates d k F proj (φ x)) ∧
  (∀ᵐ x ∂μ, CBand (leafOscillation f τ φ x) (γ/A) (γ/a)) ∧
  ENNReal.ofReal ((k : ℝ) + 1 - γ/a) ≤ GraphPacking.lowerBoxDim (range φ) ∧
  (∀ C θ : ℝ, 0 < θ → (∀ x y, dist (φ x) (φ y) ≤ C * dist x y ^ θ) → 0 < γ) ∧
  ((∀ᵐ x ∂μ, ∀ r ∈ verticalRates d k F proj (φ x), 0 < r) → 0 < γ)

def BetterOnLeaf {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (f : X ≃ X) (t : ℝ) (φ : X → Y) (x : X) (q : ℝ) : Prop :=
  q < limsup (fun r => Real.log (leafOscillation f t φ x r) / Real.log r) (𝓝[>] 0) ∨
    LeafPowerAbove f t φ x q

set_option maxHeartbeats 3600000 in
/-- The oscillation theorem, including the pointwise criterion. The final
implication allows the local power and constant to depend on the point. -/
theorem theoremC (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) (hp : ContMDiff I(d) I(k) ∞ proj)
    (hs : ∀ z, Function.Surjective (mfderiv I(d) I(k) proj z)) (hd : k < d)
    (hfac : Function.Semiconj proj F f) (hm : Continuous φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hap : 0 < a) (ha : ∀ᵐ x ∂μ, a ∈ exponentsAt I(k) f x)
    (hvert : ∀ᵐ x ∂μ, ∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x), b < a)
    (hvol : μ ≪ (μH[(k : ℝ)] : Measure M)) :
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
    ∃ τ hbase hgraph b : ℝ, 0 < τ ∧ b < τ ∧ τ < a ∧
      (∀ᵐ x ∂μ, IsGreatest (verticalRates d k F.toHomeomorph.toEquiv proj (φ x)) b ∧
        IsLeast (exponentsAt I(k) f x ∩ Ici τ) a ∧
        IsLeast (exponentsAt I(d) F (φ x) ∩ Ici τ) a) ∧
      HasFastEntropy μ f.toHomeomorph.toEquiv τ hbase ∧
      HasFastEntropy (μ.map φ) F.toHomeomorph.toEquiv τ hgraph ∧
      0 ≤ hbase - hgraph ∧
      (hbase - hgraph = 0 ↔ ∀ᵐ x ∂μ,
        φ '' FastLeaf f.toHomeomorph.toEquiv τ x = FastLeaf F.toHomeomorph.toEquiv τ (φ x)) ∧
      (0 < hbase - hgraph → 0 < b ∧ ∃ A γ : ℝ,
        OscillationConclusion d k f.toHomeomorph.toEquiv F.toHomeomorph.toEquiv
          μ proj φ τ a b A γ) ∧
      ((∃ᵐ x ∂μ, BetterOnLeaf f.toHomeomorph.toEquiv τ φ x (b/a)) →
        ∀ᵐ x ∂μ, φ '' FastLeaf f.toHomeomorph.toEquiv τ x =
          FastLeaf F.toHomeomorph.toEquiv τ (φ x)) := by
  obtain ⟨τ,du,hbase,hgraph,b,hb,hbt,ht,hta,_,hgap,hb',hg',hn,hzero,_,hpos,hgain⟩ :=
    theoremA f F μ he hp hs hd hfac hm hφ hid hap ha hvert hvol
  have hf := hgap.mono fun _ h => h.2.1
  have hF := hgap.mono fun _ h => h.2.2.1
  refine ⟨τ,hbase,hgraph,b,ht,hbt,hta,?_,hb',hg',hn,hzero,?_⟩
  · filter_upwards [hb,hf,hF] with x h₀ h₁ h₂
    exact ⟨h₀,h₁,h₂⟩
  rcases hn.eq_or_lt with hz | hl
  · exact ⟨fun h => (h.ne hz).elim, fun _ => hzero.mp hz.symm⟩
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hg.continuous, hg'⟩
  obtain ⟨G, hG, hG'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨G, hG.continuous, hG'⟩
  obtain ⟨⟨K,hK⟩,_⟩ := smooth_factor F.β_le_one hp
  obtain ⟨A,γ,haA,hA,hγ,hγt,hv,hgood,hbad⟩ :=
    critical_disk_rate f F μ he hp hs hd hfac hm hφ hid hK ht hta hf hF
      (hgap.mono fun _ h => h.2.2.2) (hpos.mp hl)
  have hbp := (hgain hl).1
  have hgb : γ ≤ b := by
    rcases hv with h | h
    · exact h.le.trans hbp.le
    · obtain ⟨_, hx, hy⟩ := (hb.and h).exists
      exact hx.2 hy
  obtain ⟨σ,hστ,hσ⟩ := exists_gap_below_cut f μ he ht hta hf
  have lo := fun θ (hθ : γ / a < θ) =>
    ae_leafBall_separation f F μ he hm hφ ht hστ hta hσ (hF.mono fun _ h => h.1.1)
      hγ (hγt.trans hta) (fun s h _ => hbad s h) hθ
  obtain ⟨hband,hpack⟩ := oscillation_band_packing hm hK hid hvol hap haA hγ
    (hγt.trans hta) lo (fun hγ' _ hθ =>
      ae_leafBall_upper (F := F.toHomeomorph.toEquiv) f μ he F.toHomeomorph.symm.continuous
        hm hφ ht hστ hta hσ haA (hA.mono fun _ h _ hh => h.2 hh) hγ' hgood hθ)
  refine ⟨fun _ => ⟨hbp,A,γ,haA,hA,hγ,hgb,hv,hband,hpack,positive_rate_of_power hγ lo,?_⟩,
    fun h => False.elim (h ?_)⟩
  · intro hall
    obtain ⟨s,hs',_,δ,hδ,R,_,hR⟩ :=
      tube_lift_of_vertical_positive f F μ he hp hs hd hfac hm hφ hid hall ht
    exact hs'.trans_le (le_of_not_gt fun h => hbad s h
      (hR.mono fun x hx => ⟨δ,hδ,R x,hx⟩))
  · filter_upwards [ae_leaf_obstruction hap hgb lo hband] with x hx
    exact fun h' => h'.elim (not_lt_of_ge hx.1) hx.2

end InvariantGraphs
