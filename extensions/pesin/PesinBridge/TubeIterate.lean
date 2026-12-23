import PesinBridge.TubeTopology

/-!
# Forward iteration in the tube topology

At one forward step, continuity controls time zero. The other backward
times are covered by the original tube after multiplying its radius by
the exponential shift. No global modulus of continuity is needed.
-/

open Filter Topology Set Metric

namespace InvariantGraphs

variable {X : Type*} [MetricSpace X] {T : X ≃ X} {t R : ℝ}

theorem exists_mapsTo_tube (hT : Continuous T) (w : X) (hR : 0 < R) :
    ∃ r > (0 : ℝ), MapsTo T (Tube T t r w) (Tube T t R (T w)) := by
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp (hT.continuousAt (x := w)) R hR
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hδ (mul_pos hR (Real.exp_pos (-t))))
  obtain ⟨hrδ, hrR⟩ := lt_min_iff.mp hr'
  refine ⟨r, hr, ?_⟩
  intro y hy i
  cases i with
  | zero =>
    have hd : dist w y ≤ r := by simpa using hy 0
    have hc' := hc ((dist_comm y w).trans_lt (hd.trans_lt hrδ))
    simpa using (dist_comm (T w) (T y)).trans_le hc'.le
  | succ i =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, T.symm_apply_apply,
      T.symm_apply_apply, Nat.cast_succ, mul_add, mul_one, add_comm, Real.exp_add, ← mul_assoc]
    exact (hy i).trans (mul_le_mul_of_nonneg_right hrR.le (Real.exp_pos _).le)

/-- Every fixed forward iterate maps some small tube inside the prescribed
tube at the image point. -/
theorem exists_iterate_mapsTo_tube (hT : Continuous T) (j : ℕ) (w : X) (hR : 0 < R) :
    ∃ r > (0 : ℝ), MapsTo T^[j] (Tube T t r w) (Tube T t R (T^[j] w)) := by
  induction j generalizing R with
  | zero => exact ⟨R, hR, fun _ hy => hy⟩
  | succ j ih =>
    obtain ⟨s, hs, hstep⟩ := exists_mapsTo_tube (t := t) hT (T^[j] w) hR
    obtain ⟨r, hr, hmap⟩ := ih hs
    rw [Function.iterate_succ']
    exact ⟨r, hr, hstep.comp hmap⟩

/-- A function continuous in target leaf coordinates pulls back to a
continuous function in the source leaf coordinates along a forward iterate. -/
theorem TubeTopology.continuousAt_comp_iterate
    {U V Y : Type*} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace Y]
    {P : U → X} {Q : V → X} (hp : TubeTopology T t P) (hq : TubeTopology T t Q)
    (hT : Continuous T) {j : ℕ} {u : U} {v : V} (he : Q v = T^[j] (P u))
    {g : X → Y} (hg : ContinuousAt (g ∘ Q) v) :
    ContinuousAt (fun z => g (T^[j] (P z))) u := by
  intro A hA
  change A ∈ 𝓝 (g (T^[j] (P u))) at hA
  rw [← he] at hA
  obtain ⟨R, hR, hsub⟩ := (hq v).1 ((g ∘ Q) ⁻¹' A) (hg hA)
  rw [he] at hsub
  obtain ⟨r, hr, hmap⟩ := exists_iterate_mapsTo_tube (t := t) hT j (P u) hR
  change (fun z => g (T^[j] (P z))) ⁻¹' A ∈ 𝓝 u
  refine mem_of_superset ((hp u).2 r hr) ?_
  intro z hz
  obtain ⟨b, hb, hb'⟩ := hsub (hmap hz)
  change g (T^[j] (P z)) ∈ A
  rw [← hb']
  exact hb

end InvariantGraphs
