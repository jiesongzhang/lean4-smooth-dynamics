/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.ConditionalTower
public import SmoothDynamics.ConditionalTransport
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# A multiplicative identity for conditional cylinder masses

The level-n cylinder through x is the atom of the label observed at time n.
If the partition increases, this atom records the labels at all earlier times.
Its conditional mass given the initial label satisfies the multiplicative
identity at all pairs of integer times on one conull set. No generation,
invertibility, finiteness of the alphabet, or ergodicity is needed.
-/

@[expose] public section

open MeasureTheory MeasurableSpace Set
open SmoothDynamics.ConditionalPlaques

namespace SmoothDynamics.ConditionalCylinder

variable {X Y : Type*} [mY : MeasurableSpace Y] [MeasurableSingletonClass Y]
    {T : X → X} {a : X → Y}

/-- A refined atom at the center. -/
def atom (T : X → X) (a : X → Y) (x : X) (n : ℕ) : Set X :=
  {y | a (T^[n] y) = a (T^[n] x)}

omit [MeasurableSingletonClass Y] in
/-- Pulling the σ-algebra back by n iterates still refines it. -/
theorem iterate_le (h : mY.comap a ≤ (mY.comap a).comap T) (n : ℕ) :
    mY.comap a ≤ mY.comap (a ∘ T^[n]) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ, ← Function.comp_assoc, ← comap_comp]
    exact h.trans (comap_mono ih)

theorem antitone (h : mY.comap a ≤ (mY.comap a).comap T) (x : X) :
    Antitone (atom T a x) := by
  rintro m n hmn y hy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hm : Measurable[mY.comap (a ∘ T^[k])] a :=
    measurable_iff_comap_le.mpr (iterate_le h k)
  apply hm.factorsThrough
  simpa only [atom, mem_ofPred_eq, Nat.add_comm m k, Function.iterate_add_apply,
    Function.comp_apply] using hy

variable [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

omit [StandardBorelSpace X] in
theorem measurableSet_atom (hT : Measurable T) (ha : Measurable a) (x : X) (n : ℕ) :
    MeasurableSet (atom T a x n) :=
  (ha.comp (hT.iterate n)) (measurableSet_singleton _)

/-- Real mass of a refined atom under the conditional probability at its center. -/
noncomputable def mass (μ : Measure X) [IsFiniteMeasure μ] (T : X → X) (a : X → Y)
    (x : X) (n : ℕ) : ℝ := (law μ a x).real (atom T a x n)

variable [MeasurableEq Y]

theorem ae_add (hT : MeasurePreserving T μ μ) (ha : Measurable a)
    (h : mY.comap a ≤ (mY.comap a).comap T) :
    ∀ᵐ x ∂μ, ∀ m n : ℕ, mass μ T a x (m + n) =
      mass μ T a x m * mass μ T a (T^[m] x) n := by
  refine ae_all_iff.mpr fun m => ?_
  have ht := hT.iterate m
  filter_upwards [ConditionalTower.ae_inter_fiber (μ := μ) (ha.comp ht.measurable)
      (iterate_le h m), ConditionalTransport.ae_map_law ht ha] with x hx he
  intro n
  have hs := measurableSet_atom hT.measurable ha (T^[m] x) n
  have hpre : T^[m] ⁻¹' atom T a (T^[m] x) n = atom T a x (m + n) := by
    ext y
    simp only [atom, mem_preimage, mem_ofPred_eq, Nat.add_comm m n, Function.iterate_add_apply]
  have hm := hx (atom T a x (m + n)) (measurableSet_atom hT.measurable ha _ _)
  change law μ a x (atom T a x (m + n) ∩ atom T a x m) =
    law μ a x (atom T a x m) * law μ (a ∘ T^[m]) x (atom T a x (m + n)) at hm
  rw [inter_eq_left.mpr (antitone h x (Nat.le_add_right m n))] at hm
  unfold mass Measure.real
  rw [hm, ENNReal.toReal_mul, ← he, Measure.map_apply ht.measurable hs, hpre]

theorem ae_succ (hT : MeasurePreserving T μ μ) (ha : Measurable a)
    (h : mY.comap a ≤ (mY.comap a).comap T) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, mass μ T a x (n + 1) = mass μ T a x 1 * mass μ T a (T x) n := by
  filter_upwards [ae_add hT ha h] with x hx n
  rw [Nat.add_comm]
  exact hx 1 n

omit [MeasurableSingletonClass Y] in
theorem ae_mass_zero (ha : Measurable a) (T : X → X) :
    ∀ᵐ x ∂μ, mass μ T a x 0 = 1 := by
  filter_upwards [ae_same_label (μ := μ) ha] with x hx
  have he : atom T a x 0 =ᵐ[law μ a x] univ := by
    filter_upwards [hx] with y hy using iff_of_true hy (mem_univ _)
  unfold mass
  rw [measureReal_congr he]
  exact probReal_univ

/-- The chain rule expanded along the orbit, including the empty product. -/
theorem ae_product (hT : MeasurePreserving T μ μ) (ha : Measurable a)
    (h : mY.comap a ≤ (mY.comap a).comap T) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, mass μ T a x n = ∏ j ∈ Finset.range n, mass μ T a (T^[j] x) 1 := by
  filter_upwards [ae_add hT ha h, ae_mass_zero (μ := μ) ha T] with x hx h0 n
  induction n with
  | zero => simpa using h0
  | succ n ih => rw [hx n 1, ih, Finset.prod_range_succ]

end SmoothDynamics.ConditionalCylinder
