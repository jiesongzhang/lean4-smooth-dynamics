module

public import Billiards.FiniteSamples
public import Billiards.EffectiveWeights
public import Billiards.OpticsGevreyPatch

/-!
# Effective derivative bounds for the quadratic schedule

The order-two Gevrey bound concerns the fixed cutoff only. The extra
factor 2^(j²) for the *sum* is retained. Thus this argument works at
the original quadratic depth.
-/

@[expose] public section
noncomputable section
namespace Billiards.Gluing
open Coding Optics.Gevrey Billiards.Effective

theorem cost_effective {lo hi D : ℝ} (h : 0 ≤ D) (hl : lo ≤ hi) (hh : hi-lo ≤ 1) :
    EffectiveBounds (patchCost (cost D)) lo hi := by
  have hm : 1 ≤ max 2 D := le_trans (by norm_num) (le_max_left _ _)
  have hc : 0 ≤ 2*(bumpRate*max 2 D) :=
    mul_nonneg (by norm_num) (mul_nonneg (zero_le_one.trans bumpRate_ge) (zero_le_one.trans hm))
  obtain ⟨b,hb,he⟩ := weight_effective hc hh
  refine ⟨b,hb,fun j ↦ le_trans ?_ (he j)⟩
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hl)
  refine le_trans ?_ (leibniz_bound bumpRate_ge hm (show (0:ℝ) ≤ 2 by norm_num) j)
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (cost_bound h (by norm_num) (j-i))
    (mul_nonneg (Nat.cast_nonneg _) (bump_nonneg i))

variable {ι : Type} {B : ι → Beam} {P : ι → ℂ → ℂ}
    {lo hi D : ℝ} {M : ℕ} {l : ι → ℕ}

theorem OnDisks.majorized (H : OnDisks B P D M l)
    (w : Placement B lo hi l) (hh : hi-lo ≤ 1) :
    Majorized (insert B P) :=
  (H.real_bounds w).patched.majorized (cost_effective H.pos w.bounds hh)

theorem OnDisks.effective (H : OnDisks B P D M l)
    (w : Placement B lo hi l) (hh : hi-lo ≤ 1)
    (s : ℕ → Finset ι) (hs : ∀ n i, i ∈ s n ↔ l i ≤ n)
    (he : EntrySamples (fun i ↦ Gluing.patch (B i) (errorAt (B i) (P i))) s) :
    SmoothName (insert B P) :=
  (H.real_bounds w).patched.from_entries hh hs he (cost_effective H.pos w.bounds hh)

end Billiards.Gluing
