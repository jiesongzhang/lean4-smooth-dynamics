import PesinBridge.CLength
import PesinBridge.TubeDistance
import Mathlib.Topology.Connected.Clopen

/-!
# Inner leaf balls by continuation in backward tubes

The forward image of an intrinsic path remains in the starting branch.
Control of ambient distances excludes the annulus of the tube. Connectedness
then excludes leaving the tube, even for a nonembedded global leaf.
-/

open Set Filter Topology

namespace InvariantGraphs

variable {X : Type*} [MetricSpace X] {f : X ≃ X} {t R δ r : ℝ} {n : ℕ} {x : X}

/-- Forward iteration preserves continuity in tube neighborhoods. -/
theorem tendsto_tube_iterate {Y : Type*} {l : Filter Y} {g : Y → X}
    (hf : Continuous f) (hi : Continuous f.symm) (hc : Tendsto g l (𝓝 x))
    (ht : ∀ ρ > 0, ∀ᶠ y in l, g y ∈ Tube f t ρ x)
    (n : ℕ) (hR : 0 < R) :
    ∀ᶠ y in l, f^[n] (g y) ∈ Tube f t R (f^[n] x) := by
  have hshort : ∀ᶠ y in l, ∀ i : Fin n,
      dist (f.symm^[i.val] (f^[n] x)) (f.symm^[i.val] (f^[n] (g y))) ≤
        R * Real.exp (-t * i.val) := by
    refine eventually_all.mpr fun i => ?_
    have h := ((hi.iterate i.val).comp (hf.iterate n)).continuousAt.tendsto.comp hc
    exact (tendsto_const_nhds.dist h).eventually_le_const
      (by rw [Function.comp_apply, dist_self]; positivity)
  have hcancel : Function.LeftInverse (⇑f.symm) (⇑f) := f.symm_apply_apply
  filter_upwards [ht (R * Real.exp (-t * n)) (by positivity), hshort] with y hy hs i
  rcases lt_or_ge i n with h | h
  · exact hs ⟨i,h⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm n j, Function.iterate_add_apply, Function.iterate_add_apply,
    hcancel.iterate n _, hcancel.iterate n _, Nat.cast_add, mul_add, Real.exp_add,
    mul_comm (Real.exp (-t * (j : ℝ))), ← mul_assoc]
  exact hy j

/-- If the central part of the tube has a gap to its boundary, and points
past the gap pull back to distance greater than r, the entire leaf ball of
radius r maps inside the tube. -/
theorem leafBall_to_tube (hf : Continuous f) (hi : Continuous f.symm)
    (hR : 0 < R) (hshrink : ∀ y ∈ Tube f t R x, dist x y < δ → y ∈ Tube f t (R/2) x)
    (hinner : ∀ y, δ ≤ dist x y → r < dist (f.symm^[n] x) (f.symm^[n] y))
    {z : X} (hz : z ∈ leafBall f t r (f.symm^[n] x)) : f^[n] z ∈ Tube f t R x := by
  obtain ⟨γ, h₀, h₁, hc, hball, hpath⟩ := leafBall_path hz
  let S := Icc (0 : ℝ) 1
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let g := fun u : S => f^[n] (γ u)
  let A := {u : S | g u ∈ Tube f t R x}
  have hg : Continuous g := (hf.iterate n).comp (continuousOn_iff_continuous_domRestrict.mp hc)
  have hclosed : IsClosed A := (isClosed_tube hi t R).preimage
    ((continuous_const (y := x)).prodMk hg)
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    have hsmall : dist x (g u) < δ := by
      by_contra! h
      have hbad := hinner (g u) h
      have hcancel : Function.LeftInverse (⇑f.symm) (⇑f) := f.symm_apply_apply
      unfold g at hbad
      rw [hcancel.iterate n _] at hbad
      exact (leafBall_dist_lt (hball _ u.property)).not_ge hbad.le
    have hhalf := hshrink _ hu hsmall
    have hval : Tendsto (fun v : S => (v : ℝ)) (𝓝 u) (𝓝[S] (u : ℝ)) := by
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        continuous_subtype_val.continuousAt (Eventually.of_forall fun v => v.property)
    have hcont : Tendsto (fun v : S => γ v) (𝓝 u) (𝓝 (γ u)) :=
      (hc u u.property).tendsto.comp hval
    have hnear := tendsto_tube_iterate hf hi hcont
      (fun ρ hρ => hval.eventually (hpath u u.property ρ hρ)) n (half_pos hR)
    filter_upwards [hnear] with v hv
    exact tube_mono (by exact (add_halves R).le) (tube_add hhalf hv)
  have hne : A.Nonempty := by
    refine ⟨⟨0,left_mem_Icc.mpr zero_le_one⟩, ?_⟩
    have hcancel : Function.LeftInverse (⇑f) (⇑f.symm) := f.apply_symm_apply
    change f^[n] (γ 0) ∈ Tube f t R x
    rw [h₀,hcancel.iterate n _]
    intro i
    rw [dist_self]
    positivity
  have hall := (isClopen_iff.mp (show IsClopen A from ⟨hclosed, hopen⟩)).resolve_left hne.ne_empty
  have hmem : (⟨1,right_mem_Icc.mpr zero_le_one⟩ : S) ∈ A := hall.symm ▸ mem_univ _
  rw [← h₁]
  exact hmem

end InvariantGraphs
