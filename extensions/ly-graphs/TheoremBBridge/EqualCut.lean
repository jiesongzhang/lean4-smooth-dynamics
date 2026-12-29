import TheoremBBridge.EntropyCut
import TheoremBBridge.SpectrumVolumeRank

/-!
# Reading Theorem B at a common spectral cut

Both flags on the two systems realize the entropy of every
increasing label between the same two rates. Equality of lower
dimensions therefore transfers to the conditional-measure comparison
for a measurable graph.
-/

open MeasureTheory MeasurableSpace Filter Set Manifold Bundle
open InvariantGraphs InvariantGraphs.SpectralOrder InvariantGraphs.LedrappierYoung
open SmoothDynamics.Frame RenormalisationCLT.Pesin
open scoped ENNReal NNReal

namespace LedrappierYoung

section Labels

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    {a t h : ℝ} {l : ℕ} {r : Fin l → ℝ}

/-- One rate for the tangent flag and all relative tube labels at t. -/
def CutEntropy (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X)
    (t a h : ℝ) : Prop :=
  FastEntropy μ T a h ∧
  ∀ {B : Type} [mB : MeasurableSpace B] [StandardBorelSpace B] {b : X → B},
    Measurable b → mB.comap b ≤ (mB.comap b).comap T → RelativeFastLabel μ T.toEquiv t b →
    FiniteStep μ T.toEquiv b ∧ stepRate μ T.toEquiv b = h

theorem FastEntropy.cut (H : FastEntropy μ T a h) (S : LeafSpectrum μ T.toEquiv (range r))
    (ht : MeasurePreserving T μ μ) (hi : Continuous T.symm)
    (hp : 0 < t) (hg : IsLeast (range r ∩ Ici t) a) (ha : t < a) :
    CutEntropy μ T t a h := by
  refine ⟨H, ?_⟩
  intro B mB hB b hb hx hsub
  exact H.step_at_cut S ht hi hp hg ha hb hx hsub

theorem CutEntropy.intrinsic (H : CutEntropy μ T t a h)
    (hf : MeasurePreserving T μ μ) (hi : Continuous T.symm) (ht : 0 < t)
    {B : Type} [MeasurableSpace B] [StandardBorelSpace B] {b : X → B}
    (G : IncreasingSubordinate μ T.toEquiv t b) : HasFastEntropy μ T.toEquiv t h := by
  obtain ⟨hi', he⟩ := H.2 G.meas G.increasing G.sub.relativeFast
  rw [← he]
  exact G.entropy hf hi ht hi'

end Labels

local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "I(" n ")" => 𝓘(ℝ, V(n))
local notation "TX(" n "," X ")" => (fun x : X => TangentSpace I(n) x)

variable {n d : ℕ} {Y X : Type}
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [ChartedSpace V(n) Y] [IsManifold I(n) 1 Y] [RiemannianBundle TX(n,Y)]
    [IsContinuousRiemannianBundle V(n) TX(n,Y)] [IsRiemannianManifold I(n) Y]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {F : Y ≃ᵐ Y} {T : X ≃ᵐ X} {proj : Y → X} {α β t a : ℝ}

set_option maxHeartbeats 800000 in
/-- Equal lower Hausdorff dimensions force equal rates at all
common cuts. A full-rank derivative almost surely suffices here. -/
theorem equal_cut_entropies
    (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hproj : ContMDiff I(n) I(d) 1 proj)
    (hs : ∀ᵐ z ∂ν, Function.Surjective (mfderiv I(n) I(d) proj z))
    (hfac : Function.Semiconj proj F T)
    (hu : ChartHolder n F β) (hl : ChartHolder d T α)
    (ht : 0 < t) (hta : t < a)
    (hg : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(d) T x ∩ Ici t) a)
    (hg' : ∀ᵐ y ∂ν, IsLeast (exponentsAt I(n) F y ∩ Ici t) a)
    (heq : lowerHD ν = lowerHD μ) :
    ∃ h, CutEntropy μ T t a h ∧ CutEntropy ν F t a h := by
  have hb := hp.ergodic_of_ergodic_semiconj he T.measurable hfac
  obtain ⟨k, lam, _, _, q, L, _, S, G⟩ := ledrappier_young_general he hF hFi hu
  obtain ⟨m, ρ, _, _, r, A, _, R, H⟩ := ledrappier_young_general hb hf hfi hl
  have inc := S.factor_surjective R he hp hF hFi hf hfi hproj hs hfac
  have J := G.alignment H S.decreasing R.decreasing fun j =>
    (inc j).imp fun _ hi => hi.1
  have Z := R.leafSpectrum hb hf hfi hl
  obtain ⟨_, hlip⟩ := smooth_lipschitz hproj
  let P := G.factor H he.toMeasurePreserving hb.toMeasurePreserving hp hfac hlip hfi.continuous Z J
  obtain ⟨x, hx, hx'⟩ := (R.full.and hg).exists
  obtain ⟨y, hy, hy'⟩ := (S.full.and hg').exists
  rw [R.exponentsAt_eq hx] at hx'
  rw [S.exponentsAt_eq hy] at hy'
  obtain ⟨j, hj⟩ := hx'.1.1
  have ha := ht.trans hta
  obtain ⟨i, hi, hi'⟩ := inc j
  have hi₀ : 0 < lam i := (hi.trans hj).symm ▸ ha
  have hj₀ : 0 < ρ j := hj.symm ▸ ha
  have hi₁ := (G.positive i).mp hi₀
  have hj₁ := (H.positive j).mp hj₀
  have hi₂ : speed lam (i.val+1) = ρ j := (speed_succ lam i.val i.isLt).trans hi
  have hind : index J.strict (speed lam) (i.val+1) = j.val+1 := by
    rcases index_cases J.strict (speed lam) (Nat.succ_pos i.val) with ⟨_, hh⟩ | ⟨l, h, h'⟩
    · exact (hh j).ne hi₂.symm |>.elim
    · rw [hi₂] at h'
      have hl' := J.strict.injective (le_antisymm (h'.2 ⟨mem_range_self j, self_mem_Ici⟩)
        (mem_Ici.mp h'.1.2))
      rwa [hl'] at h
  have hh := (P.entropy_eq_of_equal_lowerHD (riemannian_lowerHD_ne_top d μ) heq).2 (i.val+1) (Nat.succ_pos _) hi₁
  change flagEntropy ν F.toEquiv L (i.val+1) =
    flagEntropy μ T.toEquiv A (index J.strict (speed lam) (i.val+1)) at hh
  rw [hind] at hh
  refine ⟨flagEntropy ν F.toEquiv L (i.val+1), ?_, ?_⟩
  · rw [hh]
    refine FastEntropy.cut ?_ Z hb.toMeasurePreserving hfi.continuous ht hx' hta
    exact ⟨A (j.val+1), hj ▸ (H.intrinsic j hj₀).1,
      H.observations _ (Nat.succ_pos _) hj₁⟩
  · refine FastEntropy.cut ?_ (S.leafSpectrum he hF hFi hu)
      he.toMeasurePreserving hFi.continuous ht hy' hta
    exact ⟨L (i.val+1), (hi.trans hj) ▸ (G.intrinsic i hi₀).1,
      G.observations _ (Nat.succ_pos _) hi₁⟩

end LedrappierYoung
