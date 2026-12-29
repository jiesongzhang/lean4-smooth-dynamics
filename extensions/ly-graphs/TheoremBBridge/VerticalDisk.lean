import TheoremBBridge.VerticalTube
import TheoremBBridge.VerticalVolume

/-!
# The two-dimensional center-unstable disk at a simple volume spectrum

The cut is made below both positive exponents. A direction expanding
in reverse time rules out a third dimension, while the two positive
directions belong to the tangent disk.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory ENNReal NNReal
open RenormalisationCLT.Pesin InvariantGraphs SmoothDynamics.Pesin
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open LedrappierYoung.StrongArc


section Dimension

variable {M : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)]
    {α t s : ℝ} {x : M} {T : M ≃ M} {L : ImmersedLeaf I(3) M α}

theorem disk_dim_lt (h : FastDisk I(3) T t x L) (ht : 0 < t)
    {v : TangentSpace I(3) x} (hs : 0 < s) (hv : HasRate (tangentNorm 3 T.symm x v) s) :
    L.dim < 3 := by
  let s := trivializationAt E(3) TX(3,M) x
  let e := (s.continuousLinearEquivAt ℝ x (FiberBundle.mem_baseSet_trivializationAt' x)).toLinearEquiv
  let : FiniteDimensional ℝ (TangentSpace I(3) x) := e.symm.finiteDimensional
  let p : E(L.dim) →ₗ[ℝ] TangentSpace I(3) x :=
    (mfderiv 𝓘(ℝ, E(L.dim)) I(3) L.param 0).toLinearMap
  have hp : Function.Injective p := L.immersion 0
  have hn : LinearMap.range p ≠ ⊤ := by
    intro he
    have hm : v ∈ LinearMap.range p := by rw [he]; exact Submodule.mem_top
    obtain ⟨r,hr,B,_,hb⟩ := (h.tangent v).mp hm
    have hd := Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (ht.trans hr))
    obtain ⟨n,hn,he',hb'⟩ :=
      ((hd.eventually (eventually_gt_atTop B)).and ((hv.eventually_exp_le hs).and hb)).exists
    have hlt := mul_lt_mul_of_pos_right hn (Real.exp_pos (-r*n))
    rw [Function.comp_apply, ← Real.exp_add, neg_mul, add_neg_cancel] at hlt
    rw [zero_mul] at he'
    rw [neg_mul] at hb'
    exact hlt.not_ge (he'.trans hb')
  exact ((LinearMap.finrank_range_of_inj hp).trans finrank_euclideanSpace_fin).symm.trans_lt
    ((Submodule.finrank_lt hn).trans_eq (e.finrank_eq.trans finrank_euclideanSpace_fin))

end Dimension

variable {M : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    [ConnectedSpace M] [IsRiemannianManifold I(3) M]
    {μ : Measure M} [IsProbabilityMeasure μ] {α a c t : ℝ}
set_option maxHeartbeats 1300000 in
theorem ae_center_disk (f : C1PlusHolderDiffeo I(3) M α) (he : Ergodic f μ)
    (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hc : 0 < c) (ha : 2*c < a) (ht : 0 < t) (htc : t < c)
    (hb : RatesRealized 3 μ f (centerBaseRates a c)) :
    (∀ᵐ x ∂μ, IsLeast (exponentsAt I(3) f x ∩ Ici t) c) ∧
      ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(3) M α, L.dim = 2 ∧
        FastDisk I(3) f.toHomeomorph.toEquiv t x L := by
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(3) TX(3,M) := ⟨g, hg.continuous, hg'⟩
  obtain ⟨_, _, S⟩ := hb.simple_spectrum (T := f.toHomeomorph.toMeasurableEquiv)
    (centerBaseRates_strict hc ha) he f.holder.1 f.holder_symm.1
  have hcut : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(3) f x ∩ Ici t) c := by
    filter_upwards [S.full] with x hx
    have heq : exponentsAt I(3) f x = range (centerBaseRates a c) := S.exponentsAt_eq hx
    rw [heq]
    refine ⟨⟨⟨1, rfl⟩, mem_Ici.mpr htc.le⟩, ?_⟩
    rintro _ ⟨⟨i,rfl⟩,hi⟩
    fin_cases i
    · exact show c ≤ a by linarith
    · exact le_rfl
    · change t ≤ -(a+c) at hi
      linarith
  obtain ⟨_, _, _, _, htop, _⟩ := fastFubini_of_spectrum f μ he ht htc hcut hv
  refine ⟨hcut, ?_⟩
  filter_upwards [S.full, htop] with x hx hd
  obtain ⟨L, _, hL, _⟩ := hd
  obtain ⟨w, _, _, hw⟩ := (S.rates x hx).realized 2
  have hlt := disk_dim_lt hL ht (show 0 < -(-(a+c)) by linarith) hw
  have hle := S.rank_le_disk hx hL 1 htc
  simp only [S.rank_one x hx, Finset.sum_const, smul_eq_mul, mul_one] at hle
  have hd' : (Finset.Iic (1 : Fin 3)).card = 2 := by decide
  exact ⟨L, by omega, hL⟩

end
end LedrappierYoung.Vertical
