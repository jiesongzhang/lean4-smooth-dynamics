import TheoremB
import SmoothDynamics.FastLeaves

/-!
# Projected label mass at a common fast cut

Only the germ of an upper atom on a conull set must lie in a strict fast leaf.
A lower atom must contain a backward tube relative to the leaf and a
conull set. No uniform contraction prefactor on any atom is required.

The countable tail argument of `PesinBridge.CrossPositive` works directly
on the upper conditional law, testing distances after projection. Thus it
also applies when the factor has no section and the fibers have positive
relative entropy.
-/

open MeasureTheory Set Filter Metric TopologicalSpace
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.FastLeaves
open scoped NNReal Topology

namespace InvariantGraphs

namespace FastProjection

variable {M N : Type} [MetricSpace M] [MetricSpace N] [MeasurableSpace N]
  [BorelSpace N] [SecondCountableTopology N]
  {π : N → M} {f : M ≃ M} {t : ℝ}

/-- Fix a base leaf. For almost every point projecting into it, every
weighted backward tube around its projection has positive pullback mass.
The measure need not be invariant or supported on a graph. -/
theorem ae_tube_mass (hπ : Continuous π) (hi : Continuous f.symm)
    (ρ : Measure N) (x : M) (t : ℝ) :
    ∀ᵐ w ∂ρ, π w ∈ leaf f t x → ∀ r : ℝ, 0 < r →
      0 < ρ {u | ∀ n : ℕ, dist (f.symm^[n] (π w)) (f.symm^[n] (π u)) ≤
        r * Real.exp (-t * n)} := by
  let S (q : ℚ) (k : ℕ) := {u : N | ∀ n : ℕ, k ≤ n →
    dist (f.symm^[n] x) (f.symm^[n] (π u)) ≤ (q : ℝ) * Real.exp (-t * n)}
  have hs : ∀ᵐ w ∂ρ, ∀ q k, w ∈ S q k → w ∈ (ρ.restrict (S q k)).support :=
    ae_all_iff.mpr fun q => ae_all_iff.mpr fun k =>
      ae_imp_of_ae_restrict Measure.support_mem_ae
  filter_upwards [hs] with w hw hleaf r hr
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn (half_pos hr)
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    (eventually_dist_lt hleaf hq (R := fun n => (q : ℝ) * Real.exp (-t * n))
      (.of_forall fun _ => le_rfl))
  have hwk : w ∈ S q k := fun i hi' => (hk i hi').le
  have hfin : ∀ᶠ u in 𝓝 w, ∀ n ∈ Finset.range k,
      dist (f.symm^[n] (π w)) (f.symm^[n] (π u)) < r * Real.exp (-t * n) := by
    refine (eventually_all_finset _).mpr fun n _ => ?_
    exact (continuousAt_const.dist ((hi.iterate n).comp hπ).continuousAt).eventually_lt_const
      (by simpa using mul_pos hr (Real.exp_pos (-t * n)))
  obtain ⟨ε, hε, hprefix⟩ := Metric.mem_nhds_iff.mp hfin
  have hp := (Measure.mem_support_iff_forall w).mp (hw q k hwk) _ (ball_mem_nhds w hε)
  rw [Measure.restrict_apply measurableSet_ball] at hp
  refine hp.trans_le (measure_mono ?_)
  intro u hu n
  rcases lt_or_ge n k with hn | hn
  · exact (hprefix hu.1 n (Finset.mem_range.mpr hn)).le
  · refine (dist_triangle_left _ _ (f.symm^[n] x)).trans ?_
    refine (add_le_add (hwk n hn) (hu.2 n hn)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

omit [BorelSpace N] in
/-- A countable basis suffices to promote a local almost-sure statement
without making measurable choices of the neighbourhoods. -/
private theorem ae_of_local {ρ : Measure N} {p : N → Prop}
    (h : ∀ᵐ w ∂ρ, ∃ U ∈ 𝓝 w, ∀ᵐ u ∂ρ, u ∈ U → p u) :
    ∀ᵐ w ∂ρ, p w := by
  have hs : ∀ᵐ w ∂ρ, ∀ U ∈ countableBasis N, (∀ᵐ u ∂ρ, u ∈ U → p u) → w ∈ U → p w := by
    refine (ae_ball_iff (countable_countableBasis N)).mpr fun U _ => ?_
    by_cases hU : ∀ᵐ u ∂ρ, u ∈ U → p u
    · exact hU.mono fun _ hu _ => hu
    · exact ae_of_all _ fun _ hu => (hU hu).elim
  filter_upwards [h, hs] with w hw hw'
  obtain ⟨U, hU, hp⟩ := hw
  obtain ⟨V, hV, hwV, hVU⟩ := (isBasis_countableBasis N).mem_nhds_iff.mp hU
  exact hw' V hV (hp.mono fun _ hu hv => hu (hVU hv)) hwV

variable [MeasurableSpace M] [StandardBorelSpace N]
  {m : Measure M} {ν : Measure N} [IsFiniteMeasure ν]
  {F : N ≃ N} {K : ℝ≥0} {A : Label N} {B : Label M}

/-- These conditions are imposed separately on the two dynamical
systems. The exceptional sets and the cut can vary with the level. -/
def AtCut (ν : Measure N) (m : Measure M) (F : N ≃ N) (f : M ≃ M)
    (A : Label N) (B : Label M) (t : ℝ) : Prop :=
  ∃ (U : Set N) (V : Set M), (∀ᵐ z ∂ν, z ∈ U) ∧ (∀ᵐ x ∂m, x ∈ V) ∧
    (∀ᵐ z ∂ν, ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ U, dist z w < ε → A.l z = A.l w → w ∈ leaf F t z) ∧
    ∀ᵐ x ∂m, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ V, y ∈ leaf f t x →
      (∀ n : ℕ, dist (f.symm^[n] x) (f.symm^[n] y) ≤ r * Real.exp (-t * n)) →
      B.l x = B.l y

/-- The two tests may use different cutoffs, provided the corresponding
leaves are nested almost everywhere on the base. In particular the
lower test may ask for a faster tube than the upper contraction rate. -/
theorem observed_of_leaf_inclusion {r : ℝ} {U : Set N} {V : Set M}
    (hp : MeasurePreserving π ν m) (h : Function.Semiconj π F f)
    (hl : LipschitzWith K π) (hi : Continuous f.symm)
    (hU : ∀ᵐ z ∂ν, z ∈ U) (hV : ∀ᵐ x ∂m, x ∈ V)
    (ha : ∀ᵐ z ∂ν, ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ U, dist z w < ε → A.l z = A.l w → w ∈ leaf F r z)
    (hinc : ∀ᵐ x ∂m, leaf f r x ⊆ leaf f t x)
    (hb : ∀ᵐ x ∂m, ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ V, y ∈ leaf f t x →
      (∀ n : ℕ, dist (f.symm^[n] x) (f.symm^[n] y) ≤ δ * Real.exp (-t * n)) →
      B.l x = B.l y) :
    ∀ᵐ z ∂ν, 0 < (A.law ν z).real {w | B.l (π w) = B.l (π z)} := by
  have ha := ha.and (hp.quasiMeasurePreserving.ae hinc)
  have D := A.disintegration ν
  have hm : MeasurableSet {z | ¬ 0 < (A.law ν z).real {w | B.l (π w) = B.l (π z)}} :=
    (measurableSet_lt (measurable_const (a := (0 : ℝ)))
      (A.exp ν (B.pull π hp.measurable)).measurable).compl
  rw [ae_iff, ← D.total _ hm]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_ae_condExpKernel A.le ha, ae_same_label (μ := ν) A.meas,
    ae_ae_condExpKernel A.le hU, ae_ae_condExpKernel A.le (hp.quasiMeasurePreserving.ae hV),
    ae_ae_condExpKernel A.le (hp.quasiMeasurePreserving.ae hb), D.own]
    with z hz hsame hu hv hsub hown
  refine ae_iff.mp (show ∀ᵐ w ∂A.law ν z,
    0 < (A.law ν w).real {u | B.l (π u) = B.l (π w)} from ?_)
  apply ae_of_local
  filter_upwards [hz, hsame] with v hloc hlabel
  obtain ⟨⟨ε, hε, hlocal⟩, hgap⟩ := hloc
  let ρ := (A.law ν z).restrict (ball v ε)
  have hleaf : ∀ᵐ w ∂ρ, π w ∈ leaf f t (π v) := by
    filter_upwards [ae_restrict_of_ae hsame, ae_restrict_of_ae hu,
      ae_restrict_mem measurableSet_ball] with w hw hw' hdist
    apply hgap
    exact mapsTo_of_semiconj h hl
      (hlocal w hw' (by rwa [dist_comm, ← mem_ball]) (hlabel.trans hw.symm))
  refine ⟨ball v ε, ball_mem_nhds v hε, (ae_restrict_iff' measurableSet_ball).mp ?_⟩
  filter_upwards [hleaf, ae_restrict_of_ae hsub, ae_restrict_of_ae hown,
    ae_tube_mass hl.continuous hi ρ (π v) t] with w hw hw' heq htube
  obtain ⟨r, hr, hball⟩ := hw'
  rw [heq]
  let := D.finite z
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  refine ((htube hw r hr).trans_le ((measure_mono_ae ?_).trans (Measure.restrict_le_self _))).ne'
  filter_upwards [ae_restrict_of_ae hv, hleaf] with u hu' hleaf'
  exact fun hdist => (hball (π u) hu' ((leaf_eq hw).symm ▸ hleaf') hdist).symm

/-- Under a Lipschitz factor, the lower label of the centre has positive
conditional probability at almost every upper centre. -/
theorem AtCut.observed (H : AtCut ν m F f A B t) (hp : MeasurePreserving π ν m)
    (h : Function.Semiconj π F f) (hl : LipschitzWith K π) (hi : Continuous f.symm) :
    ∀ᵐ z ∂ν, 0 < (A.law ν z).real {w | B.l (π w) = B.l (π z)} := by
  obtain ⟨U, V, hU, hV, ha, hb⟩ := H
  exact observed_of_leaf_inclusion hp h hl hi hU hV ha (.of_forall fun _ => Subset.rfl) hb

end FastProjection

namespace FactorFlag

variable {M N : Type} [MetricSpace M] [MetricSpace N]
    [MeasurableSpace M] [MeasurableSpace N] [StandardBorelSpace M] [StandardBorelSpace N]
    [BorelSpace N] [SecondCountableTopology N]
    {m : Measure M} {ν : Measure N} [IsProbabilityMeasure m] [IsProbabilityMeasure ν]
    {π : N → M} {F : N ≃ N} {f : M ≃ M} {K : ℝ≥0} {q : ℕ} {χ : ℕ → ℝ}

/-- Assemble the factor comparison from separately constructed entropy
and dimension profiles. There is no projection-of-plaques hypothesis.
The auxiliary threshold may differ at each level. For an empty flag
the final hypothesis is vacuous. -/
def ofFastProfiles (hF : MeasurePreserving F ν ν) (hf : MeasurePreserving f m m)
    (hp : MeasurePreserving π ν m) (h : Function.Semiconj π F f)
    (hl : LipschitzWith K π) (hi : Continuous f.symm)
    (hχ : ∀ i, 1 ≤ i → i ≤ q → 0 < χ i)
    (hdec : ∀ i, 1 ≤ i → i < q → χ (i + 1) < χ i)
    (P : FactorProfile ν F q χ) (Q : FactorProfile m f q χ)
    (hcut : ∀ i, 1 ≤ i → i ≤ q →
      ∃ t, FastProjection.AtCut ν m F f (P.label i) (Q.label i) t) :
    FactorFlag ν m F f π where
  up_inv := hF
  base_inv := hf
  factor := hp
  intertwines := h
  L := K
  lip := hl
  q := q
  χ := χ
  pos := hχ
  dec := hdec
  up := P
  base := Q
  observed := fun i l u => (hcut i l u).elim fun _ H => H.observed hp h hl hi

end FactorFlag
end InvariantGraphs
