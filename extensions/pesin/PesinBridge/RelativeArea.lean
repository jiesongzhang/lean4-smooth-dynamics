import PesinBridge.PairMetric
import PesinBridge.OrbitTangent

/-!
# Relative area distortion along a plaque

The tangent comparison controls vectors in ordinary coordinates. Including the
variation of the metric gives the two norm comparisons for the area determinant.
-/

open MeasureTheory Bundle Manifold
open scoped ContDiff Manifold
open RenormalisationCLT.Pesin RenormalisationCLT.Pesin.Maldonado
open RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

namespace InvariantGraphs.PairAtlas

local notation "I(" d ")" => 𝓘(ℝ, Eu d)
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {k : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (Eu k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] {μ : Measure M} {α : ℝ}
    {C : CollaredTangentAtlas I(k) μ} (A : PairAtlas C)
    [CompactSpace M] [IsContMDiffRiemannianBundle I(k) 1 (Eu k) R(k,M)]

theorem N_le (x y z : M) (v w : Eu k) {m d Z : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ Z)
    (hmet : A.N x y w ≤ (1 + m*d) * A.N x z w)
    (hvec : ‖v-w‖ ≤ Z*d*‖w‖) :
    A.N x y v ≤ (1 + (m + C.coordinates.bound * C.coordinates.bound * Z)*d) * A.N x z w := by
  refine (A.N_sub x y v w).trans ((add_le_add hmet
    (mul_le_mul_of_nonneg_left (hvec.trans (mul_le_mul_of_nonneg_left
      (A.N_bounds x z w).1 (mul_nonneg hz hd))) C.coordinates.bound_pos.le)).trans_eq ?_)
  ring

variable [IsRiemannianManifold I(k) M] [IsContinuousRiemannianBundle (Eu k) R(k,M)]

set_option maxHeartbeats 1400000 in
/-- Log-area distortion in the original parameters, with a cost exponential
in the number of iterates and a Hölder factor at the final time. -/
theorem exists_log_area_bound (f : C1PlusHolderDiffeo I(k) M α)
    (L : ImmersedLeaf I(k) M α) {H : ℝ} (hH : 0 ≤ H) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 < D ∧ ∀ u : Eu L.dim,
      (∀ v : Eu L.dim,
        ‖A.tangent f L 0 0 v - A.tangent f L u 0 v‖ ≤
          H * dist (L.param 0) (L.param u) ^ α * ‖A.tangent f L 0 0 v‖ ∧
        ‖A.tangent f L 0 0 v - A.tangent f L u 0 v‖ ≤
          H * dist (L.param 0) (L.param u) ^ α * ‖A.tangent f L u 0 v‖) →
      ∀ j : ℕ,
        |Real.log (plaqueAreaJacobian I(k) (f^[j] ∘ L.param) 0) -
          Real.log (plaqueAreaJacobian I(k) (f^[j] ∘ L.param) u)| ≤
          B * Real.exp (D * j) * dist (f^[j] (L.param 0)) (f^[j] (L.param u)) ^ α := by
  obtain ⟨m, hm, hmet⟩ := A.exists_metric_bound f.β_pos f.β_le_one
  obtain ⟨K, D, hK, hD, hg⟩ := A.orbit_tangent f L hH
  let b := C.coordinates.bound
  have hb : 0 < b := C.coordinates.bound_pos
  let n := (Module.finrank ℝ (Eu L.dim) : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨n * (m + b*b*K), D, by positivity, hD, fun u hu j => ?_⟩
  let P := iteratePlaque f L j
  let x := P.param 0
  let y := P.param u
  let d := dist x y ^ α
  have hd : 0 ≤ d := Real.rpow_nonneg dist_nonneg _
  let Z := K * Real.exp (D*j)
  have hz : 0 ≤ Z := mul_nonneg hK (Real.exp_pos _).le
  have hinj (w : Eu L.dim) : Function.Injective (plaqueTangentMap I(k) P.param w) :=
    (P.immersion w).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm.injective
  have he : 0 ≤ (m + b*b*Z)*d := by positivity
  let : MeasurableSpace (TangentSpace I(k) (P.param 0)) := borel _
  let : BorelSpace (TangentSpace I(k) (P.param 0)) := ⟨rfl⟩
  let : MeasurableSpace (TangentSpace I(k) (P.param u)) := borel _
  let : BorelSpace (TangentSpace I(k) (P.param u)) := ⟨rfl⟩
  refine (abs_log_normDet_sub_le_of_norm_comparison
    (plaqueTangentMap I(k) P.param 0) (plaqueTangentMap I(k) P.param u)
    (hinj 0) (hinj u) he ?_).trans ?_
  · intro v
    rw [A.norm_tangent P.holder.1 x 0 v, A.norm_tangent P.holder.1 x u v]
    let p := A.tangent f L 0 j v
    let q := A.tangent f L u j v
    have h := hg u v (hu v).1 (hu v).2 j
    exact ⟨A.N_le x x y p q hd hz (hmet x y q).1 h.2,
      A.N_le x y x q p hd hz (hmet x y p).2 (by rw [norm_sub_rev]; exact h.1)⟩
  · have h := le_mul_of_one_le_right hm (Real.one_le_exp (by positivity : 0 ≤ D*(j:ℝ)))
    change n * ((m + b*b*Z)*d) ≤ n * (m + b*b*K) * Real.exp (D*j) * d
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (add_le_add_left h (b*b*Z)) hd) hn).trans_eq ?_
    unfold Z
    ring

end InvariantGraphs.PairAtlas
