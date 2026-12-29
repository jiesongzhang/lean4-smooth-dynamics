import TheoremBBridge.CLFlow

/-!
# A closed center curve from a fixed lattice vector

A derivative estimate and discreteness of the covering kernel force
equivariance under translation by a fixed lattice vector. Uniformly
bounded relative trajectories then identify that translation with one
time of the center flow. The lattice criterion for exact period is
separate from the construction of the curve.
-/

open Filter Set
open scoped Topology

namespace LedrappierYoung.StrongArc.Cone.Center
noncomputable section

variable {r : Fin 3 → ℝ} {ρ δ K : ℝ} {F : Coeff ≃ₜ Coeff} {e : Coeff}
    {M : Type} [AddCommGroup M] {π : Coeff →+ M} {f : M → M}

theorem commutes_of_lattice (H : Chords F r δ) (hδ : 0 ≤ δ)
    (hF : Function.Semiconj π F f) (hp : π e = 0)
    (he : ∀ i, r i * e i = e i)
    {ε : ℝ} (hε : δ * ‖e‖ < ε) (hinj : ∀ v, π v = 0 → ‖v‖ < ε → v = 0) :
    ∀ x : Coeff, F (x+e) = F x + e := by
  intro x
  have h : F (x+e) - F x - e = 0 := by
    apply hinj
    · rw [map_sub,map_sub,hF _,hF _,map_add,hp,add_zero,sub_self,sub_zero]
    refine lt_of_le_of_lt ?_ hε
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hδ (norm_nonneg _))).mpr ?_
    intro i
    have hi := H (x+e) x i
    rw [add_sub_cancel_left,Pi.add_apply,add_sub_cancel_left,he] at hi
    exact (Real.norm_eq_abs _).trans_le hi
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp h)

private theorem commutes_bounds (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hc : ∀ x : Coeff, F (x+e) = F x + e) (x : Coeff) (n : ℕ) :
    ρ^n * ‖F^[n] (x+e) - F^[n] x‖ ≤ ‖e‖ := by
  have he : F^[n] (x+e) = F^[n] x + e := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,hc]
  rw [he,add_sub_cancel_left]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hρ.le hρ'.le)

theorem tracks_of_commutes (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hc : ∀ x : Coeff, F (x+e) = F x + e) (x : Coeff) :
    Tracks F ρ x (x+e) := by
  have hi (y) : F.symm (y+e) = F.symm y + e := by
    apply F.injective
    rw [F.apply_symm_apply,hc,F.apply_symm_apply]
  exact tracks_of_both (commutes_bounds hρ hρ' hc x) (commutes_bounds hρ hρ' (F := F.symm) hi x)

variable (G : Gap r ρ δ K) (H : Chords F r δ)
include G H

theorem graph_translation (hc : ∀ x : Coeff, F (x+e) = F x + e) (x : Coeff) (t : ℝ) :
    graph G H x (t + e 1) = graph G H x t + e := by
  rw [← graph_add]
  refine (graph_iff G H _ _ _).mpr ⟨tracks_of_commutes G.rate G.shrink hc _,?_⟩
  rw [Pi.add_apply,add_sub_cancel_left]

theorem graph_periodic (hF : Function.Semiconj π F f) (hp : π e = 0)
    (he : ∀ i, r i * e i = e i) {ε : ℝ} (hε : δ * ‖e‖ < ε)
    (hinj : ∀ v, π v = 0 → ‖v‖ < ε → v = 0) (x : Coeff) :
    Function.Periodic (fun t => π (graph G H x t)) (e 1) := by
  have hc := commutes_of_lattice H G.error.le hF hp he hε hinj
  intro t
  change π (graph G H x (t + e 1)) = π (graph G H x t)
  rw [graph_translation G H hc,map_add,hp,add_zero]

theorem graph_separation (x : Coeff) {s t : ℝ}
    (h : π (graph G H x s) = π (graph G H x t))
    {a : ℝ} (hl : ∀ v, π v = 0 → ∃ k : ℤ, v 1 = k • a) :
    ∃ k : ℤ, s - t = k • a := by
  have hh := hl (graph G H x s - graph G H x t) (by rw [map_sub,h,sub_self])
  rwa [Pi.sub_apply,graph_height,graph_height,add_sub_add_left_eq_sub] at hh

end
end LedrappierYoung.StrongArc.Cone.Center
