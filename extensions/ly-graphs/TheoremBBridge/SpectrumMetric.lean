import LedrappierYoung.RiemannianChart

/-!
# A Lipschitz bound for a smooth factor

Use the local metric estimates for a pair of points in each chart.
The source and target dimensions may differ. Only the source needs
to be compact for the global conclusion.
-/

open Set Manifold Bundle Filter
open scoped Topology NNReal

namespace LedrappierYoung

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

variable {n d : ℕ} {N M : Type} [MetricSpace N] [ChartedSpace E(n) N]
    [IsManifold I(n) 1 N] [RiemannianBundle TX(n,N)]
    [IsContinuousRiemannianBundle E(n) TX(n,N)] [IsRiemannianManifold I(n) N]
    [MetricSpace M] [ChartedSpace E(d) M] [IsManifold I(d) 1 M]
    [RiemannianBundle TX(d,M)] [IsContinuousRiemannianBundle E(d) TX(d,M)]
    [IsRiemannianManifold I(d) M] {proj : N → M}

/-- A C¹ map between Riemannian manifolds without boundary is locally Lipschitz. -/
theorem smooth_locally_lipschitz (hproj : ContMDiff I(n) I(d) 1 proj) : LocallyLipschitz proj := by
  intro z
  obtain ⟨S, hS, hs, A, hA, ha⟩ := riemannian_chart (d := n) z
  obtain ⟨V, hV, _, B, hB, hb⟩ := riemannian_chart (d := d) (proj z)
  let e := chartAt E(n) z
  let g := chartAt E(d) (proj z)
  have hcoord := (contMDiffAt_iff.mp (hproj z)).2
  change ContDiffWithinAt ℝ 1 (g ∘ proj ∘ e.symm) (range id) (e z) at hcoord
  rw [range_id, contDiffWithinAt_univ] at hcoord
  obtain ⟨K, U, hU, hK⟩ := hcoord.exists_lipschitzOnWith
  have he : ContinuousAt e z := e.continuousAt (mem_chart_source E(n) z)
  refine ⟨⟨B * (K * A), by positivity⟩, S ∩ (proj ⁻¹' V ∩ e ⁻¹' U),
    inter_mem hS (inter_mem ((hproj z).continuousAt hV) (he hU)),
    LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro x ⟨hx, hx', hu⟩ y ⟨hy, hy', hv⟩
  have h := hK.dist_le_mul (e x) hu (e y) hv
  simp only [Function.comp_apply, e.left_inv (hs hx), e.left_inv (hs hy)] at h
  refine (hb _ hx' _ hy').2.trans ((mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left (ha _ hx _ hy).1 K.coe_nonneg)) hB.le).trans_eq ?_)
  change B * (K * (A * dist x y)) = B * (K * A) * dist x y
  simp only [mul_assoc]

/-- On a compact source this supplies the Lipschitz constant needed for
the comparison of partial entropies at all cuts. -/
theorem smooth_lipschitz [CompactSpace N] (hproj : ContMDiff I(n) I(d) 1 proj) :
    ∃ K : ℝ≥0, LipschitzWith K proj := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_univ
    (smooth_locally_lipschitz hproj).locallyLipschitzOn
  exact ⟨K, lipschitzOnWith_univ.mp hK⟩

end LedrappierYoung
