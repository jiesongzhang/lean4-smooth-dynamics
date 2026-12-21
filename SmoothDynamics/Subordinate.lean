/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import SmoothDynamics.BoundaryClearance
public import SmoothDynamics.StableGraph

/-!
# Past partitions and generation modulo null sets

Recording the present and the entire past gives an increasing partition. The next
refinement adds precisely the next symbol. For a standard Borel system, separation
on a conull set implies generation modulo null sets by the Lusin–Souslin theorem.
-/

@[expose] public section

open MeasureTheory MeasurableSpace Set

namespace SmoothDynamics.Subordinate

variable {X Y : Type*}

/-- The past name includes the symbol at time zero. -/
def past (T : X ≃ X) (a : X → Y) (x : X) (n : ℕ) : Y := a (T.symm^[n] x)

@[simp] theorem past_zero (T : X ≃ X) (a : X → Y) (x : X) : past T a x 0 = a x := rfl

@[simp] theorem past_succ (T : X ≃ X) (a : X → Y) (x : X) (n : ℕ) :
    past T a (T x) (n + 1) = past T a x n := by
  simp [past, Function.iterate_succ_apply]

variable [mY : MeasurableSpace Y] {T : X ≃ X} {a : X → Y}

/-- The partition by past names, viewed as a σ-algebra. -/
abbrev pastAlg (T : X ≃ X) (a : X → Y) : MeasurableSpace X :=
  MeasurableSpace.comap (past T a) inferInstance

/-- The shift refines the past by exactly one new observation. -/
theorem refinement (T : X ≃ X) (a : X → Y) :
    (pastAlg T a).comap T = mY.comap (a ∘ T) ⊔ pastAlg T a := by
  have eq : ∀ (b : X → ℕ → Y), MeasurableSpace.comap b inferInstance =
      ⨆ n : ℕ, mY.comap (fun x => b x n) := fun b => comap_process_pi (fun n x => b x n)
  unfold pastAlg
  rw [comap_comp, eq, eq (past T a), ← sup_iSup_nat_succ]
  simp only [Function.comp_def, past_succ, past_zero]

theorem increasing (T : X ≃ X) (a : X → Y) :
    pastAlg T a ≤ (pastAlg T a).comap T :=
  (refinement T a).symm ▸ le_sup_right

variable [mX : MeasurableSpace X] {μ : Measure X}

theorem measurable_past (hi : Measurable T.symm) (ha : Measurable a) :
    Measurable (past T a) :=
  measurable_pi_iff.mpr fun n => ha.comp (hi.iterate n)

/-- Any measurable label whose future names distinguish points on a conull set
generates the full σ-algebra modulo null sets. No topological decoder is needed. -/
theorem generating_of_injOn [StandardBorelSpace X] [StandardBorelSpace Y]
    {f : X → X} (hf : Measurable f) (ha : Measurable a) {s : Set X}
    (hs : MeasurableSet s) (hfull : ∀ᵐ x ∂μ, x ∈ s)
    (hinj : InjOn (fun x (n : ℕ) => a (f^[n] x)) s) :
    mX ≤ eventuallyMeasurableSpace (⨆ n : ℕ, (mY.comap a).comap (f^[n])) (ae μ) := by
  let g := fun x (n : ℕ) => a (f^[n] x)
  have hg : Measurable g := measurable_pi_iff.mpr fun n => ha.comp (hf.iterate n)
  have hg' : Measurable[⨆ n : ℕ, (mY.comap a).comap (f^[n])] g := by
    apply measurable_iff_comap_le.mpr
    have eq : MeasurableSpace.comap g inferInstance =
        ⨆ n : ℕ, mY.comap (a ∘ f^[n]) := comap_process_pi (fun n => a ∘ f^[n])
    simp only [eq, comap_comp, le_refl]
  intro u hu
  have him : MeasurableSet (g '' (u ∩ s)) :=
    (hu.inter hs).image_of_measurable_injOn hg (hinj.mono inter_subset_right)
  refine ⟨_, hg' him, ?_⟩
  filter_upwards [hfull] with x hx
  change x ∈ u ↔ g x ∈ g '' (u ∩ s)
  constructor
  · exact fun h => ⟨x, ⟨h, hx⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hys⟩, he⟩
    exact (hinj hys hx he) ▸ hy

variable [MetricSpace X] {ε ρ : ℝ}

/-- Points whose distances to the center contract at a prescribed rate for all
backward times. This is a metric condition on the given dynamics. -/
def contracting (T : X ≃ X) (ρ : ℝ) (x : X) : Set X :=
  {y | ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ dist x y * ρ ^ n}

/-- A local hyperbolicity hypothesis. Two points that stay ε-close for the
whole past satisfy the stated backward contraction estimate. -/
def ContractsPast (T : X ≃ X) (ε ρ : ℝ) : Prop :=
  ∀ x y, (∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) < ε) → y ∈ contracting T ρ x

omit mX mY in
/-- A fine observation distinguishes orbits under the local contraction hypothesis.
Apply the contraction estimate from time n back to time zero. -/
theorem names_injective (hρ : 0 ≤ ρ) (hlt : ρ < 1) (hc : ContractsPast T ε ρ)
    (hf : ∀ x y, a x = a y → dist x y < ε) :
    Function.Injective (fun x (n : ℕ) => past T a (T^[n] x)) := by
  intro x y h
  have hb (n : ℕ) : dist x y ≤ ε * ρ ^ n := by
    have he (k : ℕ) : dist (T.symm^[k] (T^[n] x)) (T.symm^[k] (T^[n] y)) < ε :=
      hf _ _ (congrFun (congrFun h n) k)
    have hd := hc _ _ he n
    have hi : Function.LeftInverse T.symm T := T.symm_apply_apply
    rw [hi.iterate n x, hi.iterate n y] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (he 0).le (pow_nonneg hρ _))
  apply dist_le_zero.mp
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hlt).const_mul ε
  rw [mul_zero] at ht
  exact ge_of_tendsto' ht hb

open Metric

omit mX mY in
/-- From a boundary clearance estimate for one orbit, get a whole contracting
plaque inside a single past atom. -/
theorem plaque_subset_atom {δ : ℝ} {x : X} (hρ : 0 < ρ)
    (h : ∀ (n : ℕ) (y : X), dist (T.symm^[n] x) y < δ * ρ ^ n →
      a (T.symm^[n] x) = a y) :
    contracting T ρ x ∩ ball x δ ⊆ {y | past T a y = past T a x} := by
  rintro y ⟨hy, hb⟩
  apply funext
  intro n
  have hd : dist x y < δ := by rwa [dist_comm]
  exact (h n _ ((hy n).trans_lt (mul_lt_mul_of_pos_right hd (pow_pos hρ n)))).symm

omit mX mY in
theorem atom_subset_plaque (hc : ContractsPast T ε ρ)
    (hf : ∀ x y, a x = a y → dist x y < ε) (x : X) :
    {y | past T a y = past T a x} ⊆ contracting T ρ x ∩ ball x ε := by
  intro y hy
  exact ⟨hc x y fun n => hf _ _ (congrFun hy n).symm, hf _ _ (congrFun hy 0)⟩

/-- A measurable partition is locally subordinate here if its atom contains a
relative ball in the contracting set at almost every center, and is contained
in that contracting set inside the chosen scale. -/
def LocallySubordinate (μ : Measure X) (T : X ≃ X) (ε ρ : ℝ) (l : X → Y) : Prop :=
  ∀ᵐ x ∂μ, ∃ δ : ℝ, 0 < δ ∧ contracting T ρ x ∩ ball x δ ⊆ {y | l y = l x} ∧
    {y | l y = l x} ⊆ contracting T ρ x ∩ ball x ε

/-- Finite symbols with a subordinate, increasing and generating past.
Compactness is used to choose finitely many balls and invariant measure to
control the boundaries of their backward names. -/
theorem exists_subordinate [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ]
    (hT : Measurable T) (hi : MeasurePreserving T.symm μ μ)
    (hε : 0 < ε) (hρ : 0 < ρ) (hlt : ρ < 1) (hc : ContractsPast T ε ρ) :
    ∃ k : ℕ, ∃ a : X → Fin k → Bool, Measurable a ∧
      Measurable (past T a) ∧ pastAlg T a ≤ (pastAlg T a).comap T ∧
      mX ≤ eventuallyMeasurableSpace (⨆ n : ℕ, (pastAlg T a).comap (T^[n])) (ae μ) ∧
      LocallySubordinate μ T ε ρ (past T a) := by
  obtain ⟨k, a, ha, hf, hδ⟩ := BoundaryClearance.exists_fine_label hi hε
    (fun n => pow_pos hρ n) (summable_geometric_of_lt_one hρ.le hlt)
  have hp := measurable_past hi.measurable ha
  refine ⟨k, a, ha, hp, increasing T a, generating_of_injOn hT hp MeasurableSet.univ
    (ae_of_all _ fun _ => mem_univ _) (names_injective hρ.le hlt hc hf).injOn, ?_⟩
  filter_upwards [hδ] with x hx
  obtain ⟨δ, hd, hs⟩ := hx
  exact ⟨δ, hd, plaque_subset_atom hρ hs, atom_subset_plaque hc hf x⟩

/-- In the product model the relative orbit estimate supplies the local
contraction hypothesis at every scale, even for unbounded individual orbits. -/
theorem contractsPast_of_cross {S U : Type*} [MetricSpace S] [MetricSpace U]
    {e : S × U ≃ S × U} {q : NNReal}
    (h : StableGraph.IsCrossContracting e.symm q) (ε : ℝ) :
    ContractsPast e ε q := by
  intro z w hd n
  have hb : BddAbove (Set.range fun i : ℕ => dist (e.symm^[i] z) (e.symm^[i] w)) := by
    refine ⟨ε, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (hd i).le
  rw [h.dist_eq_of_bddAbove hb, mul_comm]
  exact h.dist_iterate_le_of_bddAbove hb n

end SmoothDynamics.Subordinate
