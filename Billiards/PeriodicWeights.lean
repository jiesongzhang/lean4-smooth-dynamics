module

public import Billiards.EffectiveWeights
public import Billiards.OpticsGevreyJets

/-!
# Derivative evaluation for a periodic Gevrey coordinate

One period of an order-two estimate gives a global growth program.
Only the values on the dense dyadic grid remain to be provided.
-/

@[expose] public section
noncomputable section
namespace Billiards.Optics.Gevrey
open Effective Set
open scoped ContDiff

theorem of_period (g : ℝ → ℝ) {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic g T) (h : Global g) : AllOrders g := by
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x ↦
    (h {x} isCompact_singleton).smooth x (mem_singleton_iff.mpr rfl)),?_⟩
  intro s hs
  obtain ⟨C,hC,he⟩ := (h (Icc 0 T) isCompact_Icc).order s hs
  refine ⟨C,hC,?_⟩
  intro k x
  let z := ⌊x/T⌋
  have hz : x - z*T ∈ Icc 0 T := by
    have h₁ := (le_div_iff₀ hT).mp (Int.floor_le (x/T))
    have h₂ := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (x/T))
    unfold z
    constructor <;> linarith
  have h' : (fun y ↦ g (y - z*T)) = g := by
    funext y
    exact (hp.int_mul z).sub_eq y
  have hh := he k _ hz
  have eq : iteratedDeriv k (fun t ↦ g (t-z*T)) x = iteratedDeriv k g (x-z*T) := by
    rw [iteratedDeriv_comp_sub_const (f := g) (s := z*T)]
  rw [h'] at eq
  rw [← eq] at hh
  exact hh

theorem periodic_evaluation {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic g T) (h : Global g) (hs : Sampled g) :
    SmoothName g :=
  (of_period g hT hp h).effective hs

end Billiards.Optics.Gevrey
