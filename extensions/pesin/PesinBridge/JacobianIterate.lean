module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import SmoothDynamics.ConditionalCylinder

/-!
# Iterating a Jacobian identity on increasing atoms

A one-step transport identity restricts to every deeper future atom.
At time i we use the reference measure at the new center, restricted
to the atom for the remaining n − i steps.
-/

@[expose] public section

open MeasureTheory MeasurableSpace Set
open scoped ENNReal
open SmoothDynamics.ConditionalCylinder

namespace InvariantGraphs

variable {X Y : Type*} [MeasurableSpace X] [mY : MeasurableSpace Y]
    [MeasurableSingletonClass Y] {a : X → Y} {J : X → ℝ≥0∞}

/-- Restrict a one-step Jacobian identity to the atom observed k steps
after the image. No finiteness of the reference measures is required. -/
theorem map_withDensity_restrict_atom_succ {T : X → X} {x : X} {ρ σ : Measure X}
    (hT : Measurable T) (ha : Measurable a)
    (hinc : mY.comap a ≤ (mY.comap a).comap T)
    (hstep : ((ρ.restrict (atom T a x 1)).withDensity J).map T = σ) (k : ℕ) :
    ((ρ.restrict (atom T a x (k + 1))).withDensity J).map T =
      σ.restrict (atom T a (T x) k) := by
  have hm := measurableSet_atom hT ha (T x) k
  have he : T ⁻¹' atom T a (T x) k = atom T a x (k + 1) := by
    ext y
    simp only [atom, mem_preimage, mem_ofPred_eq, Function.iterate_succ_apply]
  have hsub : atom T a x (k + 1) ⊆ atom T a x 1 := antitone hinc x (Nat.succ_pos k)
  rw [← hstep, Measure.restrict_map hT hm, restrict_withDensity (hT hm),
    Measure.restrict_restrict (hT hm), he, inter_eq_left.mpr hsub]

/-- Every finite cylinder admits a chain of reference measures transported
by the same Jacobian at each step. Pointwise almost-sure bounds on the
reference measures pass to every member of the chain before its last step. -/
theorem ae_iterate_jacobian {f : X ≃ X} {μ : Measure X} {m : X → Measure X}
    {P : X → X → Prop} (hf : MeasurePreserving f μ μ) (ha : Measurable a)
    (hinc : mY.comap a ≤ (mY.comap a).comap f)
    (hbase : ∀ᵐ x ∂μ, ∀ᵐ y ∂m x, a y = a x)
    (hstep : ∀ᵐ x ∂μ, (((m x).restrict (atom f a x 1)).withDensity J).map f = m (f x))
    (hs : ∀ᵐ x ∂μ, ∀ᵐ y ∂m x, P x y) (n : ℕ) :
    ∀ᵐ x ∂μ, ∃ w : ℕ → Measure X, w 0 = (m x).restrict (atom f a x n) ∧
      w n = m (f^[n] x) ∧
      (∀ i < n, ((w i).withDensity J).map f = w (i + 1)) ∧
      ∀ i < n, ∀ᵐ y ∂w i, P (f^[i] x) y := by
  have hall : ∀ᵐ x ∂μ, ∀ i : ℕ,
      (((m (f^[i] x)).restrict (atom f a (f^[i] x) 1)).withDensity J).map f = m (f (f^[i] x)) ∧
      ∀ᵐ y ∂m (f^[i] x), P (f^[i] x) y :=
    ae_all_iff.mpr fun i => (hf.iterate i).quasiMeasurePreserving.ae (hstep.and hs)
  filter_upwards [hall, (hf.iterate n).quasiMeasurePreserving.ae hbase] with x hx hb
  let w (i : ℕ) := (m (f^[i] x)).restrict (atom f a (f^[i] x) (n - i))
  refine ⟨w, rfl, ?_, ?_, fun i _ => ae_restrict_of_ae (hx i).2⟩
  · unfold w
    rw [Nat.sub_self]
    exact Measure.restrict_eq_self_of_ae_mem hb
  · intro i hi
    have hi' : n - i = n - (i + 1) + 1 :=
      (Nat.sub_sub n i 1 ▸ Nat.sub_add_cancel (show 1 ≤ n - i from Nat.sub_pos_of_lt hi)).symm
    unfold w
    rw [hi', Function.iterate_succ_apply']
    exact map_withDensity_restrict_atom_succ hf.measurable ha hinc (hx i).1 _

end InvariantGraphs
