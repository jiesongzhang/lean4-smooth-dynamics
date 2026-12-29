import PesinBridge.RelativeArea
import PesinBridge.InitialWindow

/-!
# Pointwise forward distortion on a fast leaf

We compute the logarithmic Jacobian from consecutive transported areas.
The ambient Lipschitz constant converts the Hölder factor for the next
iterate to the current one.
-/

open Filter MeasureTheory Set Bundle Manifold Topology
open scoped ContDiff Manifold MeasureTheory
open SmoothDynamics.Pesin RenormalisationCLT.Pesin
open RenormalisationCLT.Pesin.Maldonado

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {k du : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I(k) M]
    {α t : ℝ}

    [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [CompactSpace M]

set_option maxHeartbeats 1600000 in
/-- At any fast disk with the tube topology there is a backward tube on
which the intrinsic logarithmic Jacobian has forward Hölder control. -/
theorem fast_pointwise_holder (f : C1PlusHolderDiffeo I(k) M α)
    {x : M} {L : ImmersedLeaf I(k) M α}
    (hL : FastDisk I(k) f.toHomeomorph.toEquiv t x L)
    (htop : TubeTopology f.toHomeomorph.toEquiv t L.param) :
    ∃ r C D : ℝ, 0 < r ∧ 0 ≤ C ∧ 0 < D ∧
      ∀ w ∈ Tube f.toHomeomorph.toEquiv t r x, ∀ j : ℕ,
        |tubeLogJacobian f.toHomeomorph.toEquiv t L.dim (f^[j] x) -
          tubeLogJacobian f.toHomeomorph.toEquiv t L.dim (f^[j] w)| ≤
          C * Real.exp (D * j) * dist (f^[j] x) (f^[j] w) ^ α := by
  have hx : L.param 0 = x := hL.center
  subst x
  obtain ⟨g, hgm, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hgm.continuous, hmetric⟩
  let : IsContMDiffRiemannianBundle I(k) 1 E(k) R(k,M) :=
    ⟨g, hgm.of_le (by simp), hmetric⟩
  let : Nonempty M := ⟨L.param 0⟩
  obtain ⟨C⟩ := exists_collaredTangentAtlas I(k) (Measure.dirac (L.param 0))
  obtain ⟨A⟩ := PairAtlas.nonempty C
  obtain ⟨r, H, hr, hH, hinit⟩ := A.initial_window f.β_pos f.β_le_one hL
  obtain ⟨B, D, hB, hD, harea⟩ := A.exists_log_area_bound f L hH
  obtain ⟨c, hf⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff f f.holder.1
  refine ⟨r, B * Real.exp D * (c:ℝ)^α + B, D, hr, by positivity, hD, ?_⟩
  intro w hw j
  obtain ⟨u, rfl, h₀⟩ := hinit w hw
  have ha := harea u (fun v => ⟨(h₀ v).1, (h₀ v).2⟩)
  let d := fun i : ℕ => dist (f^[i] (L.param 0)) (f^[i] (L.param u)) ^ α
  have hstep (i : ℕ) : d (i+1) ≤ (c:ℝ)^α * d i := by
    unfold d
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← Real.mul_rpow c.coe_nonneg dist_nonneg]
    exact Real.rpow_le_rpow dist_nonneg (hf.dist_le_mul _ _) f.β_pos.le
  rw [tubeLogJacobian_iterate f L htop 0 j, tubeLogJacobian_iterate f L htop u j]
  exact abs_increment_sub_le hB hstep ha j

end InvariantGraphs
