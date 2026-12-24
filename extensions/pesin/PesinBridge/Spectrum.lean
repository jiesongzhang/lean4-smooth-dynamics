import PesinBridge.Shift
import SmoothDynamicsErgodic.BundleSpectrum

/-!
# From tangent-space multiplicities to adapted frames at a gap

The splitting at a point is determined by the two-sided growth test. Thus a
multiplicity table that was constructed without a particular Borel frame may
be used in every such frame, including a pullback along an invariant section.
-/

open Filter MeasureTheory ErgodicTheory Module Bundle Manifold
open scoped Topology
open SmoothDynamics.ExactFlags SmoothDynamics.MatrixFlags SmoothDynamics.Frame

noncomputable section
namespace SmoothDynamics.Pesin

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
  {d : ℕ} {σ a : ℝ} {m : ℝ → ℕ}

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

/-- A gap in a real-indexed multiplicity table. -/
def RankGap (m : ℝ → ℕ) (σ a : ℝ) : Prop :=
  σ < a ∧ 0 < m a ∧ ∀ c, σ < c → 0 < m c → a ≤ c

/-- A gap above the greatest vertical exponent persists on the total space. -/
theorem RankGap.lift {mF : ℝ → ℕ} {b : ℝ} (h : RankGap m σ a)
    (ha : m a ≤ mF a) (hb : IsGreatest {r | m r < mF r} b) (hσ : b ≤ σ) :
    RankGap mF σ a := by
  refine ⟨h.1, h.2.1.trans_le ha, fun c hc hm => h.2.2 c hc (hm.trans_le ?_)⟩
  exact le_of_not_gt fun hlt => hc.not_ge ((hb.2 (show c ∈ {r | m r < mF r} from hlt)).trans hσ)

section Cut

variable {k : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [MeasurableSpace M] [ChartedSpace E(k) M] [ChartedSpace E(d) N]
    [IsManifold I(k) 1 M] [RiemannianBundle R(k,M)] [RiemannianBundle R(d,N)]
    {F : N ≃ N} {f : M ≃ M} {proj : N → M} {mF : ℝ → ℕ} {z : N} {b : ℝ}

/-- Choose the shift strictly below a prescribed cut τ in the gap.
Finiteness of the spectrum follows from independence of the tangent spaces. -/
theorem exists_rankGap_before (l : Choice k M)
    (hs : SpectrumAt d k F f proj mF m z) (ha : 0 < m a)
    {τ : ℝ} (ht : 0 < τ) (hb : b < τ) (hta : τ ≤ a)
    (hcut : ∀ c, 0 < m c → c < a → c < τ) :
    ∃ σ, max 0 b < σ ∧ σ < τ ∧ RankGap m σ a := by
  obtain ⟨_, V, _, hV, hdim, _⟩ := hs
  let : FiniteDimensional ℝ (TangentSpace I(k) (proj z)) :=
    (l.e (proj z)).symm.toLinearEquiv.finiteDimensional
  have hfin : Set.Finite {r | 0 < m r ∧ r < a} := by
    refine (Submodule.finite_ne_bot_of_iSupIndep hV.indep).subset ?_
    intro r hr
    change V r ≠ ⊥
    rw [Ne, ← Submodule.finrank_eq_zero, (hdim r).2]
    exact hr.1.ne'
  let S := insert (max 0 b) {r | 0 < m r ∧ r < a}
  have hm : max 0 b ∈ S := Set.mem_insert _ _
  obtain ⟨c, hc, hmax⟩ := (hfin.insert (max 0 b)).exists_maximal ⟨_, hm⟩
  have hle : ∀ r ∈ S, r ≤ c :=
    fun _ hr => le_of_not_gt fun h => h.not_ge (hmax hr h.le)
  have hct : c < τ := by
    rcases Set.mem_insert_iff.mp hc with he | h
    · rw [he]
      exact max_lt ht hb
    · exact hcut c h.1 h.2
  obtain ⟨s, hcs, hst⟩ := exists_between hct
  refine ⟨s, (hle _ hm).trans_lt hcs, hst, hst.trans_le hta, ha, ?_⟩
  intro r hr hmr
  exact le_of_not_gt fun h => hr.not_ge ((hle r (Set.mem_insert_of_mem _ ⟨hmr, h⟩)).trans hcs.le)

/-- The three conditions on a in the manuscript suffice to select a gap. -/
theorem exists_rankGap_of_spectrum (l : Choice k M)
    (hs : SpectrumAt d k F f proj mF m z) (ha : 0 < m a) (ha' : 0 < a) (hb : b < a) :
    ∃ σ, max 0 b < σ ∧ RankGap m σ a := by
  obtain ⟨s, hs', _, hg⟩ := exists_rankGap_before l hs ha ha' hb le_rfl (fun _ _ h => h)
  exact ⟨s, hs', hg⟩

end Cut

theorem firstAbove_of_regular {A : X → Matrix (Fin d) (Fin d) ℝ}
    (hgap : RankGap m σ a)
    (hreg : ∀ᵐ x ∂μ, ∃ U, Regular T A x U ∧ ∀ i, finrank ℝ (U i) = m i) :
    FirstAbove T μ A σ a := by
  refine ⟨hgap.1, ?_⟩
  filter_upwards [hreg] with x hx
  obtain ⟨U, hU, hdim⟩ := hx
  have ha : U a ≠ ⊥ := by
    rw [Ne, ← Submodule.finrank_eq_zero, hdim]
    exact hgap.2.1.ne'
  obtain ⟨v, hvm, hv⟩ := (U a).ne_bot_iff.mp ha
  refine ⟨⟨v, hv, (hU.pure a v hvm hv).1.2⟩, ?_⟩
  intro w c hw hc hrate
  unfold HasForwardRate at hrate
  have he : lambdaBar A T x w = c := hrate.limsup_eq
  have hm : c ∈ lyapunovSpectrum A T x := he ▸ lambdaBar_mem_lyapunovSpectrum hU.growth hw
  apply hgap.2.2 c hc
  rw [← hdim, Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  exact (hU.mem_spectrum c).mp hm

variable {N : Type} [TopologicalSpace N] [MeasurableSpace N]
    [ChartedSpace E(d) N] [IsManifold I(d) 1 N] [RiemannianBundle R(d,N)]
    [T2Space N] [CompactSpace N] [BorelSpace N] [IsProbabilityMeasure μ]
    {φ : X → N} {F : N ≃ N}

/-- The rates in the intrinsic tangent splitting are exactly the rates of
the matrix cocycle in any bounded Borel frame. -/
theorem firstAbove_of_tangentRanks (u : Choice d N) (hT : Ergodic T μ)
    (hF : ContMDiff I(d) I(d) 1 F) (hi : ContMDiff I(d) I(d) 1 F.symm)
    (hm : Measurable φ) (hφ : Function.Semiconj φ T F)
    (hgap : RankGap m σ a)
    (hranks : ∀ᵐ x ∂μ, ∃ W, TangentSplitting d F (φ x) W ∧
      ∀ i, finrank ℝ (W i) = m i) :
    FirstAbove T μ (gen u F ∘ φ) σ a := by
  obtain ⟨hdet, hmeas, hint, hinv⟩ := gen_spec u F hF hi hm μ
  apply firstAbove_of_regular hgap
  filter_upwards [hranks, ae_flags hT (gen u F ∘ φ) hdet hmeas hint hinv,
    isUltrametricGrowth_lambdaBar hT hdet hmeas hint hinv] with x hx hf hg
  obtain ⟨W, hW, hdim⟩ := hx
  obtain ⟨U, ht, hind, hp, hr, hs⟩ := hf
  have hU : Regular T (gen u F ∘ φ) x U := ⟨hg, ht, hind, hp, hr, hs⟩
  have hV := pull_regular u hF hi hφ hU
  refine ⟨U, hU, fun i => ?_⟩
  have he : pull u (φ x) U i = W i := by
    ext v
    exact (hV.test i v).trans (hW.test i v).symm
  rw [← rank_pull u (φ x) U i, he, hdim]

/-- Pullback along any measurable observation. Use the identity for a base
system, or the invariant section for the graph measure. -/
theorem exists_gap_linearData_of_tangentRanks (u : Choice d N) (hT : Ergodic T μ)
    (hF : ContMDiff I(d) I(d) 1 F) (hi : ContMDiff I(d) I(d) 1 F.symm)
    (hm : Measurable φ) (hφ : Function.Semiconj φ T F)
    (hgap : RankGap m σ a)
    (hranks : ∀ᵐ x ∂μ, ∃ W, TangentSplitting d F (φ x) W ∧
      ∀ i, finrank ℝ (W i) = m i) :
    ∃ du ds : ℕ, 0 < du ∧ du + ds = d ∧ ∀ ε > 0,
      Nonempty (GapLinearData T μ (gen u F ∘ φ) σ a ε du ds) := by
  obtain ⟨hdet, hmeas, hint, hinv⟩ := gen_spec u F hF hi hm μ
  exact exists_gap_linearData hT (gen u F ∘ φ) hmeas hdet hint hinv
    (firstAbove_of_tangentRanks u hT hF hi hm hφ hgap hranks)

variable {k : ℕ} {M : Type} [TopologicalSpace M] [MeasurableSpace M]
    [ChartedSpace E(k) M] [IsManifold I(k) 1 M] [RiemannianBundle R(k,M)]
    [T2Space M] [CompactSpace M] [BorelSpace M]
    {f : M ≃ M} {proj : N → M} {mF : ℝ → ℕ} {b : ℝ}

/-- Apply the exact sequence in `Frame.spectrum` to the two cocycles over the
same ergodic base. Both sets of adapted coordinates use the same gap. -/
theorem paired_gap_linearData (u : Choice d N) (l : Choice k M) (hT : Ergodic T μ)
    (hF : ContMDiff I(d) I(d) 1 F) (hi : ContMDiff I(d) I(d) 1 F.symm)
    (hf : ContMDiff I(k) I(k) 1 f) (hfi : ContMDiff I(k) I(k) 1 f.symm)
    (hp : Measurable proj) (hfac : Function.Semiconj proj F f)
    (hm : Measurable φ) (hφ : Function.Semiconj φ T F)
    (hs : ∀ᵐ x ∂μ, SpectrumAt d k F f proj mF m (φ x))
    (hb : IsGreatest {r | m r < mF r} b) (hσ : b ≤ σ) (hgap : RankGap m σ a) :
    (∃ du ds : ℕ, 0 < du ∧ du + ds = d ∧ ∀ ε > 0,
      Nonempty (GapLinearData T μ (gen u F ∘ φ) σ a ε du ds)) ∧
    (∃ du ds : ℕ, 0 < du ∧ du + ds = k ∧ ∀ ε > 0,
      Nonempty (GapLinearData T μ (gen l f ∘ (proj ∘ φ)) σ a ε du ds)) := by
  have ha : m a ≤ mF a := by
    obtain ⟨x, _, _, _, _, _, _, hmult, _⟩ := hs.exists
    rw [hmult a]
    exact Nat.le_add_right _ _
  have hpφ : Function.Semiconj (proj ∘ φ) T f :=
    fun y => by simp only [Function.comp_apply, hφ y, hfac (φ y)]
  constructor
  · apply exists_gap_linearData_of_tangentRanks u hT hF hi hm hφ (hgap.lift ha hb hσ)
    filter_upwards [hs] with x hx
    obtain ⟨U, _, hU, _, hdim, _⟩ := hx
    exact ⟨U, hU, fun i => (hdim i).1⟩
  · apply exists_gap_linearData_of_tangentRanks l hT hf hfi (hp.comp hm) hpφ hgap
    filter_upwards [hs] with x hx
    obtain ⟨_, V, _, hV, hdim, _⟩ := hx
    exact ⟨V, hV, fun i => (hdim i).2⟩

end SmoothDynamics.Pesin
