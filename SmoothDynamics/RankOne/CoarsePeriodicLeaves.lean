/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.HomogeneousBoxes
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Choose

/-!
# Full stable leaves of a marked quotient

The local inverses of the orbit maps need not be given on any uniform
set. Compactness gives a common injectivity neighborhood and small
displacements for all sufficiently close pairs. For asymptotic orbits
the displacements eventually satisfy the exact model recurrence.
-/

@[expose] public section

open Filter Function Set Topology

namespace SmoothDynamics.RankOne.Coarse

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MetricSpace X] [CompactSpace X] (R : RightTranslations G X)
    (ho : ∀ x, IsLocalHomeomorph (fun g ↦ R.act g x))

include ho in
/-- A common neighborhood of injectivity for all orbit maps. -/
theorem uniform_orbit_injective :
    ∃ W ∈ 𝓝 (1 : G), ∀ x, InjOn (fun g ↦ R.act g x) W := by
  let P := fun (p : G × G) (x : X) ↦ R.act p.1 x = R.act p.2 x → p.1 = p.2
  have hu : ∀ᶠ p : G × G in 𝓝 (1, 1), ∀ y ∈ (univ : Set X), P p y := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    obtain ⟨K, hK, h₀, hi⟩ := (ho x).isLocallyInjective 1
    have hm : ∀ᶠ p : G × G in 𝓝 (1, 1), p.1 * p.2 ∈ K :=
      (continuous_fst.mul continuous_snd).continuousAt.eventually
        (hK.mem_nhds (by change (1 : G) * 1 ∈ K; rwa [one_mul]))
    rw [nhds_prod_eq] at hm
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hm
    have hy : (fun g ↦ R.act g x) '' U ∈ 𝓝 x := by
      simpa only [R.one] using (ho x).isOpenMap.image_mem_nhds hU
    filter_upwards [prod_mem_nhds (prod_mem_nhds hV hV) hy] with z hz
    rcases z with ⟨⟨a, b⟩, y⟩
    obtain ⟨⟨ha, hb⟩, w, hw, rfl⟩ := hz
    intro he
    have he' : R.act (w * a) x = R.act (w * b) x := by rw [R.mul, R.mul]; exact he
    exact mul_left_cancel (hi (hUV (show (w, a) ∈ U ×ˢ V from ⟨hw, ha⟩))
      (hUV (show (w, b) ∈ U ×ˢ V from ⟨hw, hb⟩)) he')
  rw [nhds_prod_eq] at hu
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hu
  exact ⟨U ∩ V, inter_mem hU hV, fun x a ha b hb ↦
    hUV (show (a, b) ∈ U ×ˢ V from ⟨ha.1, hb.2⟩) x (mem_univ _)⟩

include ho in
/-- Close pairs have arbitrarily small displacements in the group. -/
theorem uniform_orbit_lift {W : Set G} (hw : W ∈ 𝓝 (1 : G)) :
    ∃ δ > (0 : ℝ), ∀ x y : X, dist x y < δ → ∃ g ∈ W, R.act g x = y := by
  have hm : ∀ᶠ p : G × G in 𝓝 (1, 1), p.1⁻¹ * p.2 ∈ W :=
    (continuous_fst.inv.mul continuous_snd).continuousAt.eventually
      (by change W ∈ 𝓝 ((1 : G)⁻¹ * 1); rwa [inv_one, one_mul])
  rw [nhds_prod_eq] at hm
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hm
  let B := fun x ↦ (fun g ↦ R.act g x) '' (U ∩ V)
  have hb (x : X) : B x ∈ 𝓝 x := by
    simpa only [B, R.one] using (ho x).isOpenMap.image_mem_nhds (inter_mem hU hV)
  have hcov : (univ : Set X) ⊆ ⋃ x, interior (B x) :=
    fun x _ ↦ mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hb x)⟩
  obtain ⟨δ, hδ, hl⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun _ ↦ isOpen_interior) hcov
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  obtain ⟨z, hz⟩ := hl x (mem_univ _)
  have hx : x ∈ B z := interior_subset (hz (Metric.mem_ball_self hδ))
  have hy : y ∈ B z := interior_subset (hz (Metric.mem_ball.mpr (dist_comm x y ▸ hxy)))
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb', rfl⟩ := hy
  refine ⟨a⁻¹ * b, hUV (show (a, b) ∈ U ×ˢ V from ⟨ha.1, hb'.2⟩), ?_⟩
  rw [← R.mul, mul_inv_cancel_left]

include ho in
/-- Along asymptotic sequences the small displacements tend to the identity. -/
theorem lift_asymptotic_pairs {a b : ℕ → X}
    (hd : Tendsto (fun n ↦ dist (a n) (b n)) atTop (𝓝 0)) :
    ∃ d : ℕ → G, Tendsto d atTop (𝓝 1) ∧ ∀ᶠ n in atTop, R.act (d n) (a n) = b n := by
  have hsmall (S : Set G) (hs : S ∈ 𝓝 1) :
      ∀ᶠ n in atTop, ∃ g ∈ S, R.act g (a n) = b n := by
    obtain ⟨δ, hδ, h⟩ := uniform_orbit_lift R ho hs
    filter_upwards [hd.eventually (gt_mem_nhds hδ)] with n hn using h _ _ hn
  obtain ⟨W, hW, hi⟩ := uniform_orbit_injective R ho
  have hchoose (n : ℕ) : ∃ d : G, (∃ g ∈ W, R.act g (a n) = b n) →
      d ∈ W ∧ R.act d (a n) = b n := by
    by_cases hn : ∃ g ∈ W, R.act g (a n) = b n
    · obtain ⟨g, hg, he⟩ := hn
      exact ⟨g, fun _ ↦ ⟨hg, he⟩⟩
    · exact ⟨1, fun h ↦ (hn h).elim⟩
  choose d h using hchoose
  have he : ∀ᶠ n in atTop, d n ∈ W ∧ R.act (d n) (a n) = b n :=
    (hsmall W hW).mono h
  refine ⟨d, tendsto_def.mpr ?_, he.mono fun _ hn ↦ hn.2⟩
  intro S hs
  filter_upwards [he, hsmall (S ∩ W) (inter_mem hs hW)] with n hn hn'
  obtain ⟨g, hg, hg'⟩ := hn'
  have hdn : d n = g := hi (a n) hn.1 hg.2 (hn.2.trans hg'.symm)
  change d n ∈ S
  rw [hdn]
  exact hg.1

variable {F : X → X} (U : G ≃* G)
    (hm : ∀ g x, F (R.act g x) = R.act (U g) (F x))

omit [TopologicalSpace G] [IsTopologicalGroup G] [MetricSpace X] [CompactSpace X] in
include hm in
private theorem iterate_act (n : ℕ) (g : G) (x : X) :
    F^[n] (R.act g x) = R.act (U^[n] g) (F^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih, hm, iterate_succ_apply', iterate_succ_apply']

include ho hm in
/-- Parameterization by contracted group elements. The orbit map on
the entire contracting set is one-to-one and onto the stable set. -/
theorem stable_iff_of_orbits (hc : Continuous (fun z : G × X ↦ R.act z.1 z.2))
    (hF : Injective F) (hU : Continuous (U : G → G)) (x y : X) :
    Tendsto (fun n ↦ dist (F^[n] x) (F^[n] y)) atTop (𝓝 0) ↔
      ∃! g, Tendsto (fun n ↦ U^[n] g) atTop (𝓝 1) ∧ R.act g x = y := by
  constructor
  · intro hd
    obtain ⟨d, hd, he⟩ := lift_asymptotic_pairs R ho hd
    obtain ⟨W, hW, hi⟩ := uniform_orbit_injective R ho
    have hu : Tendsto (fun n ↦ U (d n)) atTop (𝓝 1) := by
      simpa only [comp_def, map_one] using (hU.tendsto 1).comp hd
    have hs : ∀ᶠ n in atTop, U (d n) = d (n + 1) := by
      filter_upwards [he, (tendsto_add_atTop_nat 1).eventually he,
        hu.eventually hW, (tendsto_add_atTop_nat 1).eventually (hd.eventually hW)]
        with n hn hn' ha hb
      apply hi (F^[n + 1] x) ha hb
      change R.act (U (d n)) (F^[n + 1] x) = R.act (d (n + 1)) (F^[n + 1] x)
      rw [hn', iterate_succ_apply', ← hm, hn, iterate_succ_apply']
    obtain ⟨N, hn⟩ := eventually_atTop.1 (hs.and he)
    obtain ⟨g, hg⟩ := U.surjective.iterate N (d N)
    have htail (k : ℕ) : U^[k + N] g = d (k + N) := by
      induction k with
      | zero => rwa [zero_add]
      | succ k ih =>
        rw [Nat.succ_add, iterate_succ_apply', ih]
        exact (hn _ (Nat.le_add_left N k)).1
    have ht : Tendsto (fun n ↦ U^[n] g) atTop (𝓝 1) := by
      apply (tendsto_add_atTop_iff_nat N).mp
      exact (hd.comp (tendsto_add_atTop_nat N)).congr (fun k ↦ (htail k).symm)
    have hg' : R.act g x = y := by
      apply hF.iterate N
      rw [iterate_act R U hm, hg]
      exact (hn N le_rfl).2
    refine ⟨g, ⟨ht, hg'⟩, ?_⟩
    rintro u ⟨h₁, h₂⟩
    obtain ⟨k, hu', hg''⟩ := ((h₁.eventually hW).and (ht.eventually hW)).exists
    apply U.injective.iterate k
    apply hi (F^[k] x) hu' hg''
    change R.act (U^[k] u) (F^[k] x) = R.act (U^[k] g) (F^[k] x)
    rw [← iterate_act R U hm, ← iterate_act R U hm, h₂, hg']
  · rintro ⟨g, ⟨hg, rfl⟩, _⟩
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have ha : ∀ᶠ a : G in 𝓝 1, ∀ z ∈ (univ : Set X), dist z (R.act a z) < ε := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro z _
      exact (continuous_snd.dist hc).continuousAt.eventually
        (gt_mem_nhds (by simpa only [R.one, dist_self] using hε))
    filter_upwards [hg.eventually ha] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, iterate_act R U hm]
    exact hn _ (mem_univ _)

open HomogeneousSpace

/-- For a marked quotient every stable leaf consists precisely of
translates by the model stable space, in exponential coordinates.
The same statement for the inverse gives the unstable leaves. -/
theorem stable_iff_of_marking (Λ : Subgroup G) [DiscreteTopology Λ] (m : (G ⧸ Λ) ≃ₜ X)
    (hF : Injective F) (U : G ≃* G) (hU : Continuous (U : G → G))
    (h : ∀ g, m (QuotientGroup.mk (U g)) = F (m (QuotientGroup.mk g)))
    {L : Type*} [TopologicalSpace L] [Zero L] (e : L ≃ₜ G) (he : e 0 = 1)
    {A : L → L} (hA : Semiconj e A U) (x y : X) :
    Tendsto (fun n ↦ dist (F^[n] x) (F^[n] y)) atTop (𝓝 0) ↔
      ∃! v, Tendsto (fun n ↦ A^[n] v) atTop (𝓝 0) ∧
        (markedTranslations Λ m).act (e v) x = y := by
  let T := markedTranslations Λ m
  have hc : Continuous (fun z : G × X ↦ T.act z.1 z.2) :=
    m.continuous.comp (continuous_fst.inv.smul (m.symm.continuous.comp continuous_snd))
  have hact (a b : G) : T.act a (m (QuotientGroup.mk b)) =
      m (QuotientGroup.mk (a⁻¹ * b)) := by
    change m ((translations Λ).act a (m.symm (m (QuotientGroup.mk b)))) = _
    rw [m.symm_apply_apply]
    rfl
  have heq (g : G) (z : X) : F (T.act g z) = T.act (U g) (F z) := by
    obtain ⟨w, rfl⟩ := m.surjective z
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective w
    rw [hact, ← h, ← h, hact, map_mul, map_inv]
  have ht (v : L) : Tendsto (fun n ↦ A^[n] v) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ U^[n] (e v)) atTop (𝓝 1) := by
    constructor
    · intro hv
      have ht := (e.continuous.tendsto 0).comp hv
      rw [he] at ht
      exact ht.congr fun n ↦ hA.iterate_right n v
    · intro hv
      have ht := (e.symm.continuous.tendsto (e 0)).comp (he.symm ▸ hv :
        Tendsto (fun n ↦ U^[n] (e v)) atTop (𝓝 (e 0)))
      rw [e.symm_apply_apply] at ht
      apply ht.congr
      intro n
      rw [comp_apply, ← hA.iterate_right n v, e.symm_apply_apply]
  rw [stable_iff_of_orbits T (marked_orbit_local Λ m) U heq hc hF hU]
  constructor
  · rintro ⟨g, ⟨hg, hr⟩, hu⟩
    obtain ⟨v, rfl⟩ := e.surjective g
    exact ⟨v, ⟨(ht v).mpr hg, hr⟩, fun w hw ↦
      e.injective (hu (e w) ⟨(ht w).mp hw.1, hw.2⟩)⟩
  · rintro ⟨v, ⟨hv, hr⟩, hu⟩
    refine ⟨e v, ⟨(ht v).mp hv, hr⟩, ?_⟩
    intro g hg
    obtain ⟨w, rfl⟩ := e.surjective g
    exact congrArg e (hu w ⟨(ht w).mpr hg.1, hg.2⟩)

end SmoothDynamics.RankOne.Coarse
