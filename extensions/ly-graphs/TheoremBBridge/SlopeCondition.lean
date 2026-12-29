import TheoremBBridge.SlopeIndependence

/-!
# A uniform inverse bound without choosing orientations

Take the minimum over the compact family of all unit generators
and all unit vectors of homogeneous coordinates. Every possible
sign choice is included in the same bound.
-/

open Set Filter Metric Module InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open scoped Topology

namespace LedrappierYoung.StrongArc.OrderedColumns

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {f : X → X} {A : X → W →L[ℝ] W}
    {U : X → (Fin 3 → W) → Prop} {d : X → Fin 3 → ℝ} {q : ℝ}
    (P : OrderedColumns f A U d q)

omit [Nonempty X] in
include P in
theorem compact (hc : IsClosed {v : X × (Fin 3 → W) | U v.1 v.2}) :
    IsCompact {v : X × (Fin 3 → W) | U v.1 v.2} := by
  let : ProperSpace W := FiniteDimensional.proper ℝ W
  have hp : IsCompact {p : Fin 3 → W | ∀ i, p i ∈ sphere 0 1} :=
    isCompact_pi_infinite (s := fun _ : Fin 3 => sphere (0 : W) 1) fun _ => isCompact_sphere _ _
  refine (isCompact_univ.prod hp).of_isClosed_subset hc ?_
  intro v hv
  refine ⟨mem_univ _, fun i => ?_⟩
  rw [mem_sphere, dist_zero_right, P.unit v.1 v.2 hv]

include P in
theorem lower (hc : IsClosed {v : X × (Fin 3 → W) | U v.1 v.2})
    (hn : ∀ x, ∃ p, U x p) :
    ∃ m > (0:ℝ), ∀ x p, U x p → ∀ w : H, m * ‖w‖ ≤ ‖columns p w‖ := by
  let S := {v : X × (Fin 3 → W) | U v.1 v.2} ×ˢ sphere (0 : H) 1
  let g (v : (X × (Fin 3 → W)) × H) := ‖columns v.1.2 v.2‖
  have hg : Continuous g := by
    change Continuous (fun v : (X × (Fin 3 → W)) × H =>
      ‖v.2.1.1 • v.1.2 0 + v.2.2 • v.1.2 1 + v.2.1.2 • v.1.2 2‖)
    fun_prop
  have hS : S.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨p,hp⟩ := hn x
    refine ⟨((x,p),axis 0),hp,?_⟩
    simp [axis, Prod.norm_def]
  obtain ⟨v,hv,hmin⟩ := ((P.compact hc).prod (isCompact_sphere (0:H) 1)).exists_isMinOn
    hS hg.continuousOn
  have hv' : v.2 ≠ 0 := ne_of_mem_sphere hv.2 (by norm_num)
  have hm : 0 < g v := norm_pos_iff.mpr (fun h => hv'
    (P.injective hv.1 (h.trans (map_zero _).symm)))
  refine ⟨g v,hm,fun x p hp w => ?_⟩
  by_cases hw : w = 0
  · simp [hw]
  have hw' := norm_pos_iff.mpr hw
  have hsp : ‖w‖⁻¹ • w ∈ sphere (0 : H) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hw', inv_mul_cancel₀ hw'.ne']
  have h := hmin (show ((x,p),‖w‖⁻¹ • w) ∈ S from ⟨hp,hsp⟩)
  change g v ≤ ‖columns p (‖w‖⁻¹ • w)‖ at h
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw'] at h
  exact (le_inv_mul_iff₀' hw').mp h

include P in
theorem axes (hc : IsClosed {v : X × (Fin 3 → W) | U v.1 v.2})
    (hn : ∀ x, ∃ p, U x p) (hd : finrank ℝ W = 3) :
    ∃ E : X → H ≃L[ℝ] W, Nonempty (Axes E) ∧ ∀ x, U x (fun i => E x (axis i)) := by
  obtain ⟨m,hm,hl⟩ := P.lower hc hn
  choose p hp using hn
  have hdim : finrank ℝ H = finrank ℝ W := by
    change finrank ℝ ((ℝ × ℝ) × ℝ) = _
    rw [finrank_prod, finrank_prod, finrank_self, hd]
  let E := fun x =>
    (LinearEquiv.ofInjectiveOfFinrankEq (columns (p x)) (P.injective (hp x)) hdim).toContinuousLinearEquiv
  have he (x) : (fun i => E x (axis i)) = p x := funext fun i => columns_axis (p x) i
  refine ⟨E, ⟨max 3 m⁻¹, le_max_of_le_left (by norm_num), ?_, ?_, ?_⟩, ?_⟩
  · intro x i
    rw [show E x (axis i) = p x i from congrFun (he x) i]
    exact P.unit x _ (hp x) i
  · exact fun x w => (columns_bound (P.unit x _ (hp x)) w).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · intro x w
    have h : m * ‖(E x).symm w‖ ≤ ‖E x ((E x).symm w)‖ := hl x _ (hp x) _
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact ((le_inv_mul_iff₀ hm).mpr h).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · intro x
    rw [he]
    exact hp x

end LedrappierYoung.StrongArc.OrderedColumns
