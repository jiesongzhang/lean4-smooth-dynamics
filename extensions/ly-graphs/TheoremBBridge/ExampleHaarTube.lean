import TheoremBBridge.ExampleHaar
import PesinBridge.ExampleOscillation
import PesinBridge.TubeLabel

/-!
# The expanding line in the metric of the cat base

For cuts strictly between zero and the positive exponent, a sufficiently
small backward tube is the interval of the expanding line prescribed by
its time-zero radius. For larger radii, shifting to a common past still
bounds the parameter on the entire tube.
-/

open Filter Set Real MeasureTheory
open scoped Topology

namespace InvariantGraphs.ExampleCat
noncomputable section

variable {x y : X} {t R u v : ℝ}

private theorem short_rep (z : UnitAddCircle) :
    ∃ u : ℝ, (u : UnitAddCircle) = z ∧ |u| = ‖z‖ := by
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective z
  change (w : UnitAddCircle) = z at hw
  have hz : (((round w : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨round w, by rw [zsmul_eq_mul, mul_one]⟩
  exact ⟨w - round w, by rw [AddCircle.coe_sub, hz, sub_zero, hw],
    by rw [← hw, UnitAddCircle.norm_eq]⟩

private theorem small_unique (h : (u : UnitAddCircle) = (v : UnitAddCircle))
    (h₁ : u - v ≤ 1/2) (h₂ : v - u ≤ 1/2) : u = v := by
  have hn := (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero (x := u-v)).mpr
    (by rw [abs_one, abs_le]; constructor <;> linarith)
  rw [AddCircle.coe_sub, h, sub_self, norm_zero, eq_comm, abs_eq_zero, sub_eq_zero] at hn
  exact hn

/-- A pair whose past stays close is on a single short expanding segment.
The uniform smallness excludes lattice jumps. The other coordinate would
grow under the inverse cat map. -/
theorem segment_of_past
    (h : ∀ n : ℕ, dist (T.symm^[n] x) (T.symm^[n] y) ≤ 1/10) :
    ∃ u : ℝ, E u x = y ∧ |u| = 2 * dist x y := by
  let d (n : ℕ) : X := T.symm^[n] y - T.symm^[n] x
  choose a ha hna using fun n => short_rep (d n).1
  choose b hb hnb using fun n => short_rep (d n).2
  have bd (n : ℕ) : |a n| ≤ 1/10 ∧ |b n| ≤ 1/10 := by
    rw [hna,hnb, ← max_le_iff]
    change ‖d n‖ ≤ 1/10
    rw [show ‖d n‖ = dist (T.symm^[n] x) (T.symm^[n] y) by rw [dist_comm, dist_eq_norm]]
    exact h n
  have step (n : ℕ) : T (d (n+1)) = d n := by
    have hs (z w : X) : T (z-w) = T z - T w := by
      ext <;> simp only [T,Equiv.coe_fn_mk,Prod.fst_sub,Prod.snd_sub] <;> abel
    unfold d
    rw [hs, Function.iterate_succ_apply', Function.iterate_succ_apply',
      T.apply_symm_apply, T.apply_symm_apply]
  have recu (n : ℕ) :
      b (n+1) - (lam-2)*a (n+1) = lam * (b n - (lam-2)*a n) := by
    have h₁ := (congrArg Prod.fst (step n))
    have h₂ := (congrArg Prod.snd (step n))
    obtain ⟨ha₁,ha₂⟩ := abs_le.mp (bd n).1
    obtain ⟨hb₁,hb₂⟩ := abs_le.mp (bd n).2
    obtain ⟨ha₃,ha₄⟩ := abs_le.mp (bd (n+1)).1
    obtain ⟨hb₃,hb₄⟩ := abs_le.mp (bd (n+1)).2
    have he : a (n+1) + a (n+1) + b (n+1) = a n :=
      small_unique (by rw [AddCircle.coe_add, AddCircle.coe_add, ha, hb, ha]; exact h₁)
        (by linarith) (by linarith)
    have hf : a (n+1) + b (n+1) = b n :=
      small_unique (by rw [AddCircle.coe_add, ha, hb, hb]; exact h₂)
        (by linarith) (by linarith)
    rw [← he, ← hf, mul_sub lam, ← mul_assoc lam, lam_relation]
    ring
  have hh (n : ℕ) :
      b n - (lam-2)*a n = lam ^ n * (b 0 - (lam-2)*a 0) := by
    induction n with
    | zero => simp
    | succ n ih => rw [recu,ih,pow_succ',mul_assoc]
  have hz : b 0 = (lam-2)*a 0 := by
    apply sub_eq_zero.mp
    by_contra hn
    have hd := tendsto_pow_atTop_atTop_of_one_lt one_lt_lam
    obtain ⟨n,hlarge⟩ := (hd.eventually (eventually_gt_atTop
      ((1/10 + |lam-2| *(1/10)) / |b 0 - (lam-2)*a 0|))).exists
    have hbnd := (div_lt_iff₀ (abs_pos.mpr hn)).mp hlarge
    rw [← abs_of_pos (pow_pos (zero_lt_one.trans one_lt_lam) n), ← abs_mul, ← hh] at hbnd
    exact hbnd.not_ge ((abs_sub _ _).trans (add_le_add (bd n).2
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bd n).1 (abs_nonneg _))))
  have he : E (2 * a 0) x = y := by
    have hp : ((a 0 : ℝ) : UnitAddCircle) = y.1 - x.1 := ha 0
    have hq : ((b 0 : ℝ) : UnitAddCircle) = y.2 - x.2 := hb 0
    simp [E, show (lam-2)*(2*a 0)/2 = b 0 by rw [hz]; ring, hp,hq,add_sub_cancel]
  refine ⟨_,he,?_⟩
  have hd : |2 * a 0| ≤ 1 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [(bd 0).1]
  have hd' := local_distance hd x
  rw [he,dist_comm] at hd'
  linarith

end
end InvariantGraphs.ExampleCat
