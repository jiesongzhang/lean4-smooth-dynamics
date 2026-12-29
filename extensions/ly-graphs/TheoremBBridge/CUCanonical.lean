import TheoremBBridge.CUFlags
import TheoremBBridge.SlopeWindowRates
import TheoremBBridge.SpectrumVolumePure

/-!
# The ordered invariant lines are canonical

Along one orbit, the derivative on an earlier line grows as little-o
of its growth on a later line. Compactness turns pointwise separation
of the expansions into a uniform ratio. The two flags of subspaces
recovered by this comparison determine each tangent line, independently
of the coordinates, the measure, and the particular construction.
-/

open MeasureTheory Filter Manifold Bundle Set Module Asymptotics
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc

noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "I" => 𝓘(ℝ,E)

variable {M : Type} [MetricSpace M] [ChartedSpace E M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    {U V W : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {T : M ≃ M} {x : M}

namespace FiberGrowth

/-- The initial fiber is fixed even though the image fibers vary. -/
def derivative (f : M → M) (x : M) : FiberGrowth (TangentSpace I x) where
  g v n := ‖mfderiv I I (f^[n]) x v‖
  nonneg _ _ := norm_nonneg _
  zero := by funext n; rw [map_zero,norm_zero]
  add u v n := by rw [map_add]; exact norm_add_le _ _
  scale a v n := by rw [map_smul,norm_smul]

theorem step (hf : ContMDiff I I 1 T) (hU : InvariantTangentLine 3 T U)
    {u : TangentSpace I x} (hu : u ∈ U x) (n : ℕ) :
    (derivative T x).g u (n+1) =
      lineExpansion 3 T U (T^[n] x) * (derivative T x).g u n := by
  simp only [derivative]
  rw [Function.iterate_succ',mfderiv_comp x (hf.mdifferentiable one_ne_zero _)
    ((hf.iterate n).mdifferentiable one_ne_zero _), ContinuousLinearMap.comp_apply,
    hU.norm_eq _ (hU.iterate_mem hf hu n)]

omit [IsManifold I ∞ M] in
theorem start (T : M → M) (u : TangentSpace I x) : (derivative T x).g u 0 = ‖u‖ := by
  change ‖mfderiv I I id x u‖ = ‖u‖
  rw [mfderiv_id]
  rfl

theorem positive (hf : ContMDiff I I 1 T) (hi : ContMDiff I I 1 T.symm)
    (hU : InvariantTangentLine 3 T U) {u : TangentSpace I x} (hu : u ∈ U x)
    (hn : u ≠ 0) (n : ℕ) : 0 < (derivative T x).g u n := by
  induction n with
  | zero => rw [start]; exact norm_pos_iff.mpr hn
  | succ n ih =>
    rw [step hf hU hu]
    exact mul_pos (hU.expansion_pos hf hi _) ih

variable [CompactSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

set_option maxHeartbeats 900000 in
theorem dominated (hf : ContMDiff I I 1 T) (hi : ContMDiff I I 1 T.symm)
    (hU : InvariantTangentLine 3 T U) (hV : InvariantTangentLine 3 T V)
    (hlt : ∀ y, lineExpansion 3 T U y < lineExpansion 3 T V y)
    {u v : TangentSpace I x} (hu : u ∈ U x) (hv : v ∈ V x) (hn : v ≠ 0) :
    (derivative T x).g u =o[atTop] (derivative T x).g v := by
  let r (y : M) := lineExpansion 3 T U y / lineExpansion 3 T V y
  have hp := hV.expansion_pos hf hi
  have hc : Continuous r := (hU.continuous_expansion hf).div (hV.continuous_expansion hf)
    (fun y => (hp y).ne')
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn ⟨x,mem_univ _⟩ hc.continuousOn
  have hr : 0 < r z := div_pos (hU.expansion_pos hf hi z) (hp z)
  have hr' : r z < 1 := (div_lt_one (hp z)).mpr (hlt z)
  have he (y : M) : lineExpansion 3 T U y ≤ r z * lineExpansion 3 T V y :=
    (div_le_iff₀ (hp y)).mp (hz (mem_univ y))
  let c := ‖u‖ / ‖v‖
  have h (n : ℕ) : (derivative T x).g u n ≤
      (r z ^ n * c) * (derivative T x).g v n := by
    induction n with
    | zero =>
      rw [start,start,pow_zero,one_mul,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]
    | succ n ih =>
      rw [step hf hU hu,step hf hV hv,pow_succ]
      apply (mul_le_mul (he _) ih ((derivative T x).nonneg _ _)
        (mul_pos hr (hp _)).le).trans_eq
      ring
  have ht : Tendsto (fun n : ℕ => r z ^ n * c) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').mul_const c
  refine IsLittleO.of_bound fun a ha => ?_
  filter_upwards [ht.eventually (gt_mem_nhds ha)] with n hn'
  rw [Real.norm_of_nonneg ((derivative T x).nonneg _ _),
    Real.norm_of_nonneg ((derivative T x).nonneg _ _)]
  exact (h n).trans (mul_le_mul_of_nonneg_right hn'.le ((derivative T x).nonneg _ _))

omit [CompactSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem reverse_lt (hf : ContMDiff I I 1 T) (hi : ContMDiff I I 1 T.symm)
    (hU : InvariantTangentLine 3 T U) (hV : InvariantTangentLine 3 T V)
    (hlt : ∀ y, lineExpansion 3 T U y < lineExpansion 3 T V y) (y : M) :
    lineExpansion 3 T.symm V y < lineExpansion 3 T.symm U y := by
  obtain ⟨z,rfl⟩ := T.surjective y
  rw [hU.expansion_inverse hf hi,hV.expansion_inverse hf hi]
  simpa only [one_div] using one_div_lt_one_div_of_lt (hU.expansion_pos hf hi z) (hlt z)

theorem ordered (hf : ContMDiff I I 1 T) (hi : ContMDiff I I 1 T.symm)
    (hU : InvariantTangentLine 3 T U) (hV : InvariantTangentLine 3 T V)
    (hW : InvariantTangentLine 3 T W)
    (huv : ∀ y, lineExpansion 3 T U y < lineExpansion 3 T V y)
    (hvw : ∀ y, lineExpansion 3 T V y < lineExpansion 3 T W y)
    {u v w : TangentSpace I x} (hu : u ∈ U x) (hv : v ∈ V x) (hw : w ∈ W x)
    (h₀ : u ≠ 0) (h₁ : v ≠ 0) (h₂ : w ≠ 0) :
    (derivative T x).Ordered u v w ∧ (derivative T.symm x).Ordered w v u := by
  refine ⟨⟨dominated hf hi hU hV huv hu hv h₁,dominated hf hi hV hW hvw hv hw h₂,
    positive hf hi hU hu h₀,positive hf hi hV hv h₁,positive hf hi hW hw h₂⟩,?_⟩
  have iU := hU.inverse hf hi
  have iV := hV.inverse hf hi
  have iW := hW.inverse hf hi
  exact ⟨dominated hi hf iW iV (reverse_lt hf hi hV hW hvw) hw hv h₁,
    dominated hi hf iV iU (reverse_lt hf hi hU hV huv) hv hu h₀,
    positive hi hf iW hw h₂,positive hi hf iV hv h₁,positive hi hf iU hu h₀⟩

end FiberGrowth

variable [CompactSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [MeasurableSpace M] {μ ν : Measure M}
    {L K : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I x)}

theorem RateWindow.unique (f : M ≃ₘ^2⟮I, I⟯ M)
    (hL : ∀ i, InvariantTangentLine 3 f (L i)) (hK : ∀ i, InvariantTangentLine 3 f (K i))
    (h : RateWindow μ f L) (k : RateWindow ν f K) : L = K := by
  have hf : ContMDiff I I 1 f.toEquiv := f.contMDiff.of_le (by decide)
  have hi : ContMDiff I I 1 f.toEquiv.symm := f.symm.contMDiff.of_le (by decide)
  funext i x
  choose u hu pu using fun j => (hL j).nontrivial x
  choose v hv pv using fun j => (hK j).nontrivial x
  obtain ⟨hl,hl'⟩ := FiberGrowth.ordered hf hi (hL 0) (hL 1) (hL 2) h.hs h.hsep
    (hu 0) (hu 1) (hu 2) (pu 0) (pu 1) (pu 2)
  obtain ⟨hk,hk'⟩ := FiberGrowth.ordered hf hi (hK 0) (hK 1) (hK 2) k.hs k.hsep
    (hv 0) (hv 1) (hv 2) (pv 0) (pv 1) (pv 2)
  have hd : finrank ℝ (TangentSpace I x) = 3 :=
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq.trans (finrank_euclideanSpace_fin (𝕜 := ℝ))
  obtain ⟨e₀,e₁,e₂⟩ := hk.unique hk' hl hl' hd
  rw [(hL i).span (hu i) (pu i), (hK i).span (hv i) (pv i)]
  fin_cases i
  · exact e₀
  · exact e₁
  · exact e₂

end
end LedrappierYoung.StrongArc
