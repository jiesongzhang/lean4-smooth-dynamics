/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarsePeriodicAtlas
import Mathlib.Tactic.Positivity

/-!
# Constructing the stable chart of the marked model

Uniform contraction controls all bounded disks. Conversely a stable
displacement whose orbit stays small in the quotient is already small
in the group. This follows by descending from a sufficiently late time
through the common injectivity neighborhood.
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace SmoothDynamics.RankOne.Coarse

variable {G X Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MetricSpace X] [CompactSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : X → X} {B : Z ≃L[ℝ] Z}

private theorem bounded_disk_decay (hs : gelfandRadius B.toContinuousLinearMap < 1)
    {r ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : Z, ‖z‖ ≤ r → ‖B^[n] z‖ < ε := by
  obtain ⟨C, q, hC, hq, hq', hd⟩ := model_decay hs Nat.one_pos
  rw [pow_one] at hd
  have ht : Tendsto (fun n : ℕ ↦ C * q ^ n * r) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul C).mul_const r
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn z hz
  have h := hd n z 0
  rw [iterate_fixed (map_zero B), sub_zero, sub_zero] at h
  exact (h.trans (mul_le_mul_of_nonneg_left hz (mul_nonneg hC (pow_pos hq _).le))).trans_lt hn

variable (R : RightTranslations G X) (ho : ∀ x, IsLocalHomeomorph (fun g ↦ R.act g x))
    (U : G ≃* G) (hm : ∀ g x, F (R.act g x) = R.act (U g) (F x))

include ho hm in
/-- A small local stable set lies in a prescribed identity neighborhood
in the acting group. The smallness threshold is independent of the center. -/
theorem small_stable_displacement (hU : Continuous (U : G → G))
    {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ δ > (0 : ℝ), ∀ x : X, ∀ g : G, Tendsto (fun n ↦ U^[n] g) atTop (𝓝 1) →
      (∀ n : ℕ, dist (F^[n] x) (F^[n] (R.act g x)) < δ) → g ∈ V := by
  obtain ⟨W, hW, hi⟩ := uniform_orbit_injective R ho
  have hpre : U ⁻¹' W ∈ 𝓝 (1 : G) :=
    hU.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hW)
  obtain ⟨δ, hδ, hl⟩ := uniform_orbit_lift R ho (inter_mem (inter_mem hV hW) hpre)
  refine ⟨δ, hδ, fun x g hg hclose ↦ ?_⟩
  have hpow (n : ℕ) : F^[n] (R.act g x) = R.act (U^[n] g) (F^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', ih, hm, iterate_succ_apply', iterate_succ_apply']
  have hstep (n : ℕ) (hn : U^[n + 1] g ∈ W) : U^[n] g ∈ V ∩ W := by
    obtain ⟨a, ha, he⟩ := hl _ _ (hclose n)
    have he' : R.act (U a) (F^[n + 1] x) = R.act (U^[n + 1] g) (F^[n + 1] x) := by
      rw [← hpow, iterate_succ_apply', ← hm, he, iterate_succ_apply']
    have heq := hi (F^[n + 1] x) (show U a ∈ W from ha.2) hn he'
    rw [iterate_succ_apply'] at heq
    exact U.injective heq ▸ ha.1
  obtain ⟨N, hn⟩ := (hg.eventually (inter_mem hV hW)).exists
  have hback (n : ℕ) (h : U^[n] g ∈ V ∩ W) : g ∈ V := by
    induction n with
    | zero => exact h.1
    | succ n ih => exact ih (hstep n h.2)
  exact hback N hn

include ho hm in
/-- A parametrization of the contracted set of the automorphism induces
a stable atlas on the compact homogeneous space. -/
theorem StableAtlas.of_action (hc : Continuous (fun z : G × X ↦ R.act z.1 z.2))
    (hF : Injective F) (hU : Continuous (U : G → G))
    {i : Z → G} (hi : IsEmbedding i) (h₀ : i 0 = 1) (he : Semiconj i B U)
    (hs : gelfandRadius B.toContinuousLinearMap < 1)
    (hfull : ∀ g, Tendsto (fun n ↦ U^[n] g) atTop (𝓝 1) → ∃ z, i z = g) :
    StableAtlas F (fun x z ↦ R.act (i z) x) := by
  have hsmall (r : ℝ) (V : Set G) (hv : V ∈ 𝓝 1) :
      ∀ᶠ n : ℕ in atTop, ∀ z : Z, ‖z‖ ≤ r → U^[n] (i z) ∈ V := by
    have h : i ⁻¹' V ∈ 𝓝 0 :=
      hi.continuous.continuousAt.preimage_mem_nhds (by rw [h₀]; exact hv)
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp h
    filter_upwards [bounded_disk_decay (r := r) hs hε] with n hn z hz
    rw [← he.iterate_right n z]
    exact hsub (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hn z hz))
  have ht (z : Z) : Tendsto (fun n ↦ U^[n] (i z)) atTop (𝓝 1) :=
    tendsto_def.mpr fun V hv ↦ (hsmall ‖z‖ V hv).mono (fun _ hn ↦ hn z le_rfl)
  have hpow (x : X) (z : Z) (n : ℕ) :
      F^[n] (R.act (i z) x) = R.act (U^[n] (i z)) (F^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', ih, hm, iterate_succ_apply', iterate_succ_apply']
  have hb : closedBall (0 : Z) 1 ∈ 𝓝 (0 : Z) := closedBall_mem_nhds _ one_pos
  rw [hi.isInducing.nhds_eq_comap, h₀] at hb
  obtain ⟨V, hv, hsub⟩ := Filter.mem_comap.mp hb
  obtain ⟨δ, hδ, hδ'⟩ := small_stable_displacement R ho U hm hU hv
  refine StableAtlas.of_local (B := 1) hF ?_ ?_ ?_ ?_ hδ ?_ ?_
  · intro x
    rw [h₀, R.one]
  · exact hc.comp ((hi.continuous.comp continuous_snd).prodMk continuous_fst)
  · intro x z w hw
    obtain ⟨W, hW, hW'⟩ := uniform_orbit_injective R ho
    obtain ⟨n, hz, hw'⟩ := (((ht z).eventually hW).and ((ht w).eventually hW)).exists
    apply hi.injective
    apply U.injective.iterate n
    apply hW' (F^[n] x) hz hw'
    change R.act (U^[n] (i z)) (F^[n] x) = R.act (U^[n] (i w)) (F^[n] x)
    rw [← hpow, ← hpow]
    exact congrArg (F^[n]) hw
  · intro r _ ε hε
    have ha : ∀ᶠ a : G in 𝓝 1, ∀ x ∈ (univ : Set X), dist x (R.act a x) < ε := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro x _
      exact (continuous_snd.dist hc).continuousAt.eventually
        (gt_mem_nhds (by simpa only [R.one, dist_self] using hε))
    filter_upwards [hsmall r _ ha] with n hn x z hz
    rw [hpow]
    exact hn z hz _ (mem_univ _)
  · intro x y hy hclose
    obtain ⟨g, ⟨hg, rfl⟩, _⟩ := (stable_iff_of_orbits R ho U hm hc hF hU x y).mp hy
    obtain ⟨z, rfl⟩ := hfull g hg
    have hz : z ∈ closedBall (0 : Z) 1 := hsub (hδ' x (i z) hg hclose)
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact ⟨z, hz, rfl⟩
  · intro r
    refine ⟨‖B.symm.toContinuousLinearMap‖ * r, fun x z hz ↦ ⟨B.symm z, ?_, ?_⟩⟩
    · exact (B.symm.toContinuousLinearMap.le_opNorm z).trans
        (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
    · rw [hm, ← he (B.symm z), B.apply_symm_apply]

open HomogeneousSpace

omit [IsTopologicalGroup G] [CompactSpace X] in
/-- The equivariance identity on the marked quotient requires only the
action on coset representatives. -/
theorem marked_orbit_action (Λ : Subgroup G) (m : (G ⧸ Λ) ≃ₜ X) (U : G ≃* G)
    (h : ∀ g, m (QuotientGroup.mk (U g)) = F (m (QuotientGroup.mk g))) (g : G) (x : X) :
    F ((markedTranslations Λ m).act g x) = (markedTranslations Λ m).act (U g) (F x) := by
  have hact (a b : G) : (markedTranslations Λ m).act a (m (QuotientGroup.mk b)) =
      m (QuotientGroup.mk (a⁻¹ * b)) := by
    change m ((translations Λ).act a (m.symm (m (QuotientGroup.mk b)))) = _
    rw [m.symm_apply_apply]
    rfl
  obtain ⟨w, rfl⟩ := m.surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective w
  rw [hact, ← h, ← h, hact, map_mul, map_inv]

variable {L : Type*} [TopologicalSpace L] [Zero L] {A : L → L}

/-- The stable atlas on the model side follows from the marked action
and the inclusion of the entire contracting linear space. -/
theorem StableAtlas.of_marking (Λ : Subgroup G) [DiscreteTopology Λ]
    (m : (G ⧸ Λ) ≃ₜ X) (hF : Injective F) (U : G ≃* G) (hU : Continuous (U : G → G))
    (h : ∀ g, m (QuotientGroup.mk (U g)) = F (m (QuotientGroup.mk g)))
    (e : L ≃ₜ G) (he : e 0 = 1) (hA : Semiconj e A U)
    {i : Z → L} (hi : IsEmbedding i) (h₀ : i 0 = 0) (hiA : Semiconj i B A)
    (hs : gelfandRadius B.toContinuousLinearMap < 1)
    (hfull : ∀ v, Tendsto (fun n ↦ A^[n] v) atTop (𝓝 0) → ∃ z, i z = v) :
    StableAtlas F (fun x z ↦ (markedTranslations Λ m).act (e (i z)) x) := by
  have hc : Continuous (fun z : G × X ↦ (markedTranslations Λ m).act z.1 z.2) :=
    m.continuous.comp (continuous_fst.inv.smul (m.symm.continuous.comp continuous_snd))
  refine StableAtlas.of_action _ (marked_orbit_local Λ m) U (marked_orbit_action Λ m U h)
    hc hF hU (e.isEmbedding.comp hi) (by rw [h₀, he]) ?_ hs ?_
  · intro z
    exact (congrArg e (hiA z)).trans (hA (i z))
  intro g hg
  obtain ⟨v, rfl⟩ := e.surjective g
  have ht : Tendsto (fun n ↦ A^[n] v) atTop (𝓝 0) := by
    have ht := (e.symm.continuous.tendsto (e 0)).comp (he.symm ▸ hg :
      Tendsto (fun n ↦ U^[n] (e v)) atTop (𝓝 (e 0)))
    rw [e.symm_apply_apply] at ht
    apply ht.congr
    intro n
    rw [comp_apply, ← hA.iterate_right n v, e.symm_apply_apply]
  obtain ⟨z, hz⟩ := hfull v ht
  exact ⟨z, congrArg e hz⟩

end SmoothDynamics.RankOne.Coarse
