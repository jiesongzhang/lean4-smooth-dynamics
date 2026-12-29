import PesinBridge.CLengthCone
import PesinBridge.CLengthLocal
import PesinBridge.SequenceTracks
import PesinBridge.ChartPairs

/-!
# Backward contraction in the ambient metric between arbitrary tube points

Weak contraction to one reference point implies a Lipschitz contraction
of the entire tube at any rate strictly below its least fast exponent.
The adapted charts have a uniform upper Lipschitz bound, so only the
change of coordinates at the initial time enters the constant.
-/

open Set Metric Bundle MeasureTheory Filter Topology
open scoped ContDiff Manifold
open RenormalisationCLT.Pesin RenormalisationCLT.Pesin.Maldonado
open SmoothDynamics.Pesin

namespace InvariantGraphs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem exists_length_error {σ t β a r : ℝ} (ht : 0 < t) (hs : σ < t)
    (ha : r < a) :
    ∃ ε : ℝ, 0 < ε ∧ ε / (β / 2) + ε ≤ t ∧
      max 0 (σ+ε) < t - ε ∧ r < a - ε := by
  have hc : ContinuousAt (fun e : ℝ => e / (β / 2)) 0 := continuousAt_id.div_const _
  have h₁ : ∀ᶠ e : ℝ in 𝓝 0, e / (β / 2) + e < t :=
    (hc.add continuousAt_id).eventually_lt_const (by simpa using ht)
  have h₂ : ∀ᶠ e : ℝ in 𝓝 0, max 0 (σ+e) < t - e :=
    (continuousAt_const.max (continuousAt_const.add continuousAt_id)).eventually_lt
      (continuousAt_const.sub continuousAt_id) (by simpa using max_lt ht hs)
  have h₃ : ∀ᶠ e : ℝ in 𝓝 0, r < a - e :=
    continuousAt_const.eventually_lt (continuousAt_const.sub continuousAt_id)
      (by simpa using ha)
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨ε, he, hε, hl, hu⟩ :=
    (hpos.and ((h₁.and (h₂.and h₃)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨ε, he, hε.le, hl, hu⟩

set_option maxHeartbeats 2000000 in
theorem ae_tube_contraction {σ t a r β : ℝ} (f : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (he : Ergodic f μ)
    (ht : 0 < t) (hs : σ < t)
    (hgap : ∀ᵐ x ∂μ, IsLeast (exponentsAt I f x ∩ Ioi σ) a) (hr : t < r) (ha : r < a) :
    ∀ᵐ x ∂μ, ∃ R > (0 : ℝ), ∃ C > (0 : ℝ), ∀ y ∈ Tube f.toHomeomorph.toEquiv t R x,
      ∀ z ∈ Tube f.toHomeomorph.toEquiv t R x, ∀ n : ℕ,
        dist (f.toHomeomorph.toEquiv.symm^[n] y) (f.toHomeomorph.toEquiv.symm^[n] z) ≤
          C * dist y z * Real.exp (-r * n) := by
  obtain ⟨ε,hε,hη,hslow,hfast⟩ := exists_length_error (β := β) ht hs ha
  obtain ⟨l,hl,hlt⟩ := exists_between hslow
  obtain ⟨g, hg, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)).exists_contMDiff
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨g,hg.continuous,hmetric⟩
  obtain ⟨C⟩ := exists_collaredTangentAtlas I μ
  let J : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  obtain ⟨du, ds, _, _, hD⟩ :=
    exists_gap_frames f.toDiffeomorph μ he (hs.trans (hr.trans ha)) hgap C.coordinates J
  obtain ⟨D⟩ := hD ε hε
  have hreg : ∀ᵐ x ∂μ, x ∈ D.data.reg := ae_iff.mpr D.data.measure_reg_compl
  filter_upwards [hreg] with x hx
  let : Nonempty M := ⟨x⟩
  let z : D.data.reg := ⟨x,hx⟩
  have htr : t - ε < r := by linarith
  obtain ⟨K,_,hseq⟩ := D.exists_gap_sequences f.holder f.β_pos f.β_le_one
  obtain ⟨δ₀,hδ₀,hcone⟩ := GapSequence.exists_cone_error hl ((hlt.trans htr).trans hfast)
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hδ₀
    (sub_pos.mpr (Real.exp_lt_exp.mpr hfast)))
  have h₁ := (hcone δ ⟨hδ,(lt_min_iff.mp hδ').1⟩).1
  have h₂ : Real.exp r ≤ Real.exp (a - ε) - δ := by linarith [(lt_min_iff.mp hδ').2]
  obtain ⟨B,hB,ρ,_,hρ,hρ',hS⟩ := hseq δ hδ
  obtain ⟨S,_,⟨A⟩⟩ := hS z
  obtain ⟨d,hd,L,hL,hpair⟩ := D.exists_chart_pairs
  have hK : 0 < D.data.K z := zero_lt_one.trans_le (D.data.one_le_K _)
  obtain ⟨R,hR,hsmall⟩ := exists_between
    (div_pos (lt_min (hρ z).1 hd) (mul_pos hB hK))
  have hb : B * D.data.K z * R < min (ρ z) d := by
    rw [mul_comm]
    exact (lt_div_iff₀ (mul_pos hB hK)).mp hsmall
  have hρ₀ := (lt_min_iff.mp hb).1
  let q (y : M) := (D.chart z).symm y
  let T := f.toHomeomorph.toEquiv
  have hchart (y : M) (hy : y ∈ Tube T t R x) (n : ℕ) :
      S.past (q y) n ∈ closedBall 0 d ∧
      D.chart (A.x (-(n : ℤ))) (S.past (q y) n) = T.symm^[n] y := by
    obtain ⟨_,heq,hn⟩ := A.past_of_tube hB (fun v => (hρ' v).2) hη hρ₀ hy n
    have hnonneg : 0 < t - ε := (le_max_left _ _).trans_lt hslow
    have he : Real.exp (-(t - ε) * n) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hnonneg.le) (Nat.cast_nonneg _))
    exact ⟨mem_closedBall_zero_iff.mpr (hn.trans
      ((mul_le_of_le_one_right (by positivity) he).trans (lt_min_iff.mp hb).2.le)),heq⟩
  refine ⟨R,hR,L*(L*D.data.K z),by positivity,?_⟩
  intro y hy w hw n
  have hp (i : ℕ) := hpair (A.x (-(i : ℤ))) _ (hchart y hy i).1 _ (hchart w hw i).1
  have hp' (i : ℕ) := (hp i).1
  have hin := (hp 0).2
  rw [(hchart y hy 0).2, (hchart w hw 0).2] at hin
  simp only [Nat.cast_zero, neg_zero, A.center, GapSequence.past,
    Function.iterate_zero_apply] at hin
  have hout := hp' n
  rw [(hchart y hy n).2,(hchart w hw n).2] at hout
  have hh := S.tracks_of_all h₁ h₂ hlt htr
    (A.tracks hB (fun v => (hρ' v).2) hη hρ₀ hy hw) n
  refine hout.trans ((mul_le_mul_of_nonneg_left hh hL.le).trans ?_)
  rw [← mul_assoc, mul_assoc L _ (dist y w)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hin hL.le) (Real.exp_pos _).le

end InvariantGraphs
