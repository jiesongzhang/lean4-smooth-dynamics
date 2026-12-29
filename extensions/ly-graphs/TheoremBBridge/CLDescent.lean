import TheoremBBridge.CLIntegral
import TheoremBBridge.CLFoliation
import TheoremBBridge.CLPeriod

/-!
# The center flow on an additive quotient

The normalized tangent field descends. Uniqueness of integral curves then
gives equivariance of the lifted flow under every deck translation. The
quotient map is used to prove joint continuity without a continuous global
choice of lifts.
-/

open Filter Set Topology

namespace LedrappierYoung.StrongArc.Cone.Center
noncomputable section

variable {r : Fin 3 → ℝ} {ρ δ γ K : ℝ} {F : Coeff ≃ₜ Coeff} {p : Coeff → Coeff}
    {M : Type} [AddCommGroup M] {π : Coeff →+ M} {f : M → M}
    (G : Gap r ρ δ K) (N : Narrow (fderiv ℝ F) r δ γ)
    (P : Line F.toEquiv (fderiv ℝ F) 1 p)
    (hF : ContDiff ℝ 1 F) (hi : ContDiff ℝ 1 F.symm) (H : Chords F r δ)

include G N P hF H in
theorem graph_velocity (x : Coeff) (s : ℝ) :
    HasDerivAt (graph G H x) (p (graph G H x s)) s := by
  rw [← tangent_eq G N P (graph G H x s)]
  exact graph_deriv G H hF x s _

include G N P hF hi H in
theorem graph_deck (hp : ∀ x y, π x = π y → p x = p y) (x d : Coeff) (hd : π d = 0)
    (s : ℝ) : graph G H (x+d) s = graph G H x s + d := by
  let u (t : ℝ) := graph G H x t + d
  have hu (t : ℝ) (_ : t ∈ (univ : Set ℝ)) : HasDerivAt u (p (u t)) t := by
    have he : p (u t) = p (graph G H x t) := hp _ _ (by unfold u; rw [
      map_add,hd,add_zero])
    rw [he]
    exact (graph_velocity G N P hF H x t).add_const d
  have h := graph_of_integral G N P hF hi H convex_univ (mem_univ 0) (mem_univ s) hu
  simpa only [u,graph_zero,sub_zero] using h

variable [TopologicalSpace M]

structure Descends (G : Gap r ρ δ K) (H : Chords F r δ)
    (π : Coeff →+ M) (u : M → ℝ → M) : Prop where
  continuous : Continuous (fun q : M × ℝ => u q.1 q.2)
  projection : ∀ x t, u (π x) t = π (graph G H x t)

include G N P hF hi H in
theorem descends (hπ : IsOpenQuotientMap π) (hp : ∀ x y, π x = π y → p x = p y) :
    ∃ u : M → ℝ → M, Descends G H π u := by
  let u (x : M) (t : ℝ) := π (graph G H (Function.surjInv hπ.surjective x) t)
  have he (x : Coeff) (t : ℝ) : u (π x) t = π (graph G H x t) := by
    let y := Function.surjInv hπ.surjective (π x)
    have hd : π (y-x) = 0 := by rw [map_sub,show π y = π x from Function.surjInv_eq hπ.surjective (π x),sub_self]
    have hh := graph_deck G N P hF hi H hp x _ hd t
    rw [add_sub_cancel] at hh
    change π (graph G H y t) = _
    rw [hh,map_add,hd,add_zero]
  refine ⟨u,?_,he⟩
  rw [← (hπ.prodMap IsOpenQuotientMap.id).continuous_comp_iff]
  change Continuous (fun q : Coeff × ℝ => u (π q.1) q.2)
  simp only [he]
  exact hπ.continuous.comp (graph_continuous G H)

namespace Descends
variable {G : Gap r ρ δ K} {H : Chords F r δ} {u : M → ℝ → M}
    (D : Descends G H π u) (hs : Function.Surjective π)
include D hs

theorem zero (x : M) : u x 0 = x := by
  obtain ⟨x,rfl⟩ := hs x
  rw [D.projection,graph_zero]

theorem add (x : M) (s t : ℝ) : u (u x s) t = u x (s+t) := by
  obtain ⟨x,rfl⟩ := hs x
  rw [D.projection,D.projection,D.projection,graph_add]

theorem maps_leaf (hf : Function.Semiconj π F f) (x : M) (s : ℝ) :
    ∃ t, f (u x s) = u (f x) t := by
  obtain ⟨x,rfl⟩ := hs x
  refine ⟨F (graph G H x s) 1 - F x 1,?_⟩
  rw [D.projection,← hf _,← hf x,D.projection,graph_map]

theorem maps_leaf_inv (hf : Function.Semiconj π F.symm f) (x : M) (s : ℝ) :
    ∃ t, f (u x s) = u (f x) t := by
  obtain ⟨x,rfl⟩ := hs x
  refine ⟨F.symm (graph G H x s) 1 - F.symm x 1,?_⟩
  rw [D.projection,← hf _,← hf x,D.projection,graph_inverse]

theorem periodic {e : Coeff} (hf : Function.Semiconj π F f) (hp : π e = 0)
    (he : ∀ i, r i * e i = e i) {ε : ℝ} (hε : δ * ‖e‖ < ε)
    (hinj : ∀ v, π v = 0 → ‖v‖ < ε → v = 0) (x : M) :
    Function.Periodic (u x) (e 1) := by
  obtain ⟨x,rfl⟩ := hs x
  rw [show u (π x) = (fun t => π (graph G H x t)) from funext (D.projection x)]
  exact graph_periodic G H hf hp he hε hinj x

theorem separation {a : ℝ} (hl : ∀ v, π v = 0 → ∃ k : ℤ, v 1 = k • a)
    (x : M) {s t : ℝ} (he : u x s = u x t) : ∃ k : ℤ, s - t = k • a := by
  obtain ⟨x,rfl⟩ := hs x
  rw [D.projection,D.projection] at he
  exact graph_separation G H x he hl

end Descends
end
end LedrappierYoung.StrongArc.Cone.Center
