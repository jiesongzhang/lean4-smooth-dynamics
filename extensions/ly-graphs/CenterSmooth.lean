import TheoremBBridge.FastEntropy

/-!
# The lifted measure of a center graph

The only spectral data used here are tangent rate witnesses on the
base and on the total space. The submersion and the graph relation
replace all projected-label, inverse-atom and product assumptions.
-/

open MeasureTheory Filter Set Bundle Manifold ErgodicTheory.Entropy
open InvariantGraphs InvariantGraphs.SpectralOrder InvariantGraphs.LedrappierYoung
open SmoothDynamics.Frame SmoothDynamics.LocalDimension
open scoped ENNReal NNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {Y X : Type}
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [ChartedSpace V(5) Y] [IsManifold I(5) 1 Y] [RiemannianBundle TX(5,Y)]
    [IsContinuousRiemannianBundle V(5) TX(5,Y)] [IsRiemannianManifold I(5) Y]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(3) X] [IsManifold I(3) 1 X] [RiemannianBundle TX(3,X)]
    [IsContinuousRiemannianBundle V(3) TX(3,X)] [IsRiemannianManifold I(3) X]
    {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {F : Y ≃ᵐ Y} {T : X ≃ᵐ X} {proj : Y → X} {φ : X → Y} {α β a c b : ℝ}

section Algebra

variable {U D : Set Y}
    {W E : ∀ x : Y, Fin 5 → Submodule ℝ (TangentSpace I(5) x)}
    {L B : ℕ → Label Y} {δ ε : ℕ → ℝ}

/-- Exact dimension with both endpoint tests, before proving strictness. -/
theorem UnstableFlag.center_law
    (G : UnstableFlag ν F U (centerGraphRates a c b) W 3 L δ)
    (J : UnstableFlag ν F.symm D (fun i => -centerGraphRates a c b i.rev) E 2 B ε)
    (S : TangentSpectrum ν F U (centerGraphRates a c b) W)
    (R : TangentSpectrum ν F.symm D (fun i => -centerGraphRates a c b i.rev) E)
    (he : Ergodic F ν)
    (hF : ContMDiff I(5) I(5) 1 F) (hFi : ContMDiff I(5) I(5) 1 F.symm)
    (hu : ChartHolder 5 F β) (hn : NoZeroRate 5 ν F)
    (hc : 0 < c) (ha : 2*c < a)
    (hks : ksEntropy ν F = ((a+c : ℝ) : EReal))
    (hcmp : flagEntropy ν F.toEquiv L 2 ≤ a) (hz : ε 1 = 0) :
    let h := flagEntropy ν F.toEquiv L 1
    flagEntropy ν F.toEquiv L 2 = a ∧ ε 2 = 1 ∧
      (h = c ↔ δ 2 - δ 1 = 1) ∧ CenterLaw ν a c h := by
  have ha' : 0 < a := by linarith
  have hac : 0 < a-c := by linarith
  have hm := G.simple_bound S 1 (show 0 < a-c from hac)
  have hl := G.simple_bound S 2 (show 0 < c from hc)
  have h₁ := G.first_bound S (by decide) (show 0 < centerGraphRates a c b 0 from ha')
  obtain ⟨h₂, hlow, hmid, hd⟩ := Center.forward_flag (G.finite he) hc ha rfl rfl rfl
    hks hcmp hm hl
  have hi := inverse_center_dimension (J.finite (Ergodic.symm (e := F) he))
    (add_pos ha' hc) hks he.toMeasurePreserving hz
  refine ⟨h₂, hi, ?_, centerLaw_of_exact hc ha hlow h₁ ?_⟩
  · rw [hmid, div_eq_iff hac.ne', one_mul]
    exact sub_right_inj.symm
  · have heq := G.exact_sum J S R he hF hFi hu hn
    rw [hd, hi, show ∀ v : ℝ, 2 + v + 1 = 3 + v from fun _ => by ring] at heq
    exact heq

end Algebra

/-- The first partial entropy has a value independent of the
increasing generating fast partition. Both endpoints are detected
by the graph law. -/
def CenterResult (ν : Measure Y) [IsProbabilityMeasure ν] (F : Y ≃ᵐ Y) (a c : ℝ) : Prop :=
  ∃ h : ℝ, FastEntropy ν F a h ∧
    (∀ h' : ℝ, FastEntropy ν F a h' → h' = h) ∧
    CenterLaw ν a c h ∧ FastEntropy ν F (a-c) a ∧
    ∃ v w : ℝ, (h = c ↔ w - v = 1) ∧
      (∀ A, FastPartition ν F.toEquiv a A →
        ∀ᵐ y ∂ν, Exact (A.law ν y) v) ∧
      (∀ A, FastPartition ν F.toEquiv (a-c) A →
        ∀ᵐ y ∂ν, Exact (A.law ν y) w)

set_option maxHeartbeats 1200000 in
/-- The lifted measure formula from tangent rates. Both flags of
the graph and the needed base levels are constructed here. -/
theorem center_of_rates
    (ht : Ergodic T μ)
    (hF : ContMDiff I(5) I(5) 1 F) (hFi : ContMDiff I(5) I(5) 1 F.symm)
    (hf : ContMDiff I(3) I(3) 1 T) (hfi : ContMDiff I(3) I(3) 1 T.symm)
    (hproj : ContMDiff I(5) I(3) 1 proj) (hfac : Function.Semiconj proj F T)
    (hφ : MeasurePreserving φ μ ν) (heq : Function.Semiconj φ T F)
    (hid : Function.LeftInverse proj φ)
    (hu : ChartHolder 5 F β) (hl : ChartHolder 3 T α)
    (hc : 0 < c) (ha : 2*c < a) (hb : a+c < b)
    (hks : ksEntropy μ T = ((a+c : ℝ) : EReal))
    (hbase : RatesRealized 3 μ T (centerBaseRates a c))
    (hgraph : RatesRealized 5 ν F (centerGraphRates a c b)) :
    CenterResult ν F a c := by
  have he := hφ.ergodic_of_ergodic_semiconj ht F.measurable heq
  have hp : MeasurePreserving proj ν μ := by
    refine ⟨hproj.continuous.measurable, ?_⟩
    rw [← hφ.map_eq, Measure.map_map hproj.continuous.measurable hφ.measurable,
      show proj ∘ φ = id from funext hid, Measure.map_id]
  have hk : ksEntropy ν F = ksEntropy μ T :=
    le_antisymm
      (ksEntropy_le_of_isFactorMap ⟨hφ, F.measurable, heq.comp_eq⟩ ht.toMeasurePreserving
        he.toMeasurePreserving)
      (ksEntropy_le_of_isFactorMap ⟨hp, T.measurable, hfac.comp_eq⟩ he.toMeasurePreserving
        ht.toMeasurePreserving)
  have hfin := (hk.trans hks).trans_ne (EReal.coe_ne_top _)
  have hA := centerGraphRates_strict hc ha hb
  have hB := centerBaseRates_strict hc ha
  have hn := hgraph.noZeroRate (T := F) hA (centerGraphRates_ne hc ha hb) he hF hFi
  have hn' := hbase.noZeroRate (T := T) hB (centerBaseRates_ne hc ha) ht hf hfi
  obtain ⟨P, Q, _⟩ := ledrappier_young_both he hF hFi hu hn
  obtain ⟨D, _, _⟩ := ledrappier_young_both ht hf hfi hl hn'
  obtain ⟨U, W, q, L, δ, S, G, _⟩ := P.simple_of_realized hA hgraph
  obtain ⟨V, E, p, B, ε, R, J, _⟩ := Q.simple_of_realized (inverse_rates_strict hA)
    (hgraph.inverse (T := F) hA he hF hFi)
  obtain ⟨_, _, r, A, _, M, H, _⟩ := D.simple_of_realized hB hbase
  have hq := G.length_of_signs (p := 3) (by decide) (centerGraphRates_pos hc ha hb)
  have hp' := J.length_of_signs (p := 2) (by decide) (centerGraphRates_inverse_pos hc ha hb)
  have hr := H.length_of_signs (p := 2) (by decide) (centerBaseRates_pos hc ha)
  subst q p r
  have ha' : 0 < a := by linarith
  have hac : 0 < a-c := by linarith
  have hb' : 0 < b := by linarith
  obtain ⟨_, hLip⟩ := smooth_lipschitz hproj
  have h₁ : 0 < centerGraphRates a c b 0 := ha'
  have h₂ : 0 < centerGraphRates a c b 1 := hac
  have h₀ : 0 < centerBaseRates a c 0 := ha'
  have hmin : IsLeast (range (centerBaseRates a c) ∩ Ici (a-c)) a := by
    refine ⟨⟨⟨0, rfl⟩, mem_Ici.mpr (by linarith)⟩, ?_⟩
    rintro _ ⟨⟨i, rfl⟩, hi⟩
    have h' := mem_Ici.mp hi
    fin_cases i
    · exact le_rfl
    · change a - c ≤ c at h'
      linarith
    · change a - c ≤ -(a+c) at h'
      linarith
  have hfirst := H.first_bound M (by decide) h₀
  change flagEntropy μ T.toEquiv A 1 ≤ a at hfirst
  have hcmp : flagEntropy ν F.toEquiv L 2 ≤ a :=
    ((G.intrinsic 1 h₂).1.entropy_le (H.intrinsic 0 h₀).1
      (M.leafSpectrum ht hf hfi hl)
      he.toMeasurePreserving ht.toMeasurePreserving hp hfac hLip hfi.continuous
      (G.observations 2 (by decide) (by decide)) (H.observations 1 le_rfl (by decide))
      h₂ hmin hk hfin).trans hfirst
  have hinv : Function.Semiconj proj F.symm T.symm := by
    intro z
    apply T.injective
    rw [T.apply_symm_apply, ← hfac, F.apply_symm_apply]
  have htop (i : Fin 3) : -centerBaseRates a c i.rev < b := by
    fin_cases i
    · exact show -(-(a+c)) < b by linarith
    · exact show -c < b by linarith
    · exact show -a < b by linarith
  have hz : ε 1 = 0 := by
    obtain ⟨_, _, M'⟩ := (hbase.inverse (T := T) hB ht hf hfi).simple_spectrum
      (T := T.symm) (inverse_rates_strict hB) (Ergodic.symm (e := T) ht) hfi hf
    have hi : FastPartition ν F.symm.toEquiv b (B 1) := by
      have hj := (J.intrinsic 0 ((J.positive 0).mpr (by decide))).1
      change FastPartition ν F.symm.toEquiv (-(-b)) (B 1) at hj
      rwa [neg_neg] at hj
    exact hi.zero_of_graph
      (M'.leafSpectrum (Ergodic.symm (e := T) ht) hfi hf (hl.inverse hf hfi))
      hp hinv hLip hf.continuous hφ hid hb' htop (J.profile.dim 1 le_rfl (by decide))
  obtain ⟨hsecond, _, hd, hres⟩ := G.center_law J S R he hF hFi hu hn hc ha (hk.trans hks) hcmp hz
  have hfst : FastEntropy ν F a (flagEntropy ν F.toEquiv L 1) :=
    ⟨L 1, (G.intrinsic 0 h₁).1, G.observations 1 le_rfl (by decide)⟩
  refine ⟨_, hfst, ?_, hres, ⟨L 2, (G.intrinsic 1 h₂).1, ?_⟩, δ 1, δ 2, hd,
    (G.intrinsic 0 h₁).2, (G.intrinsic 1 h₂).2⟩
  · exact fun _ h => FastEntropy.unique
      (S.leafSpectrum he hF hFi hu)
      he.toMeasurePreserving hFi.continuous ha' ⟨0, rfl⟩ hfin h hfst
  · rw [← hsecond]
    exact G.observations 2 (by decide) (by decide)

end LedrappierYoung
