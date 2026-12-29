import TheoremBBridge.CLDescent
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Algebra.Ring.Periodic

/-!
# The center circles on a flat quotient

If a primitive center translation survives under the perturbed lift,
the entire flow factors through a jointly continuous free circle action.
The quotient of each trajectory by its period is an embedded circle.
-/

open Filter Set Topology

namespace LedrappierYoung.StrongArc.Cone.Center
noncomputable section

variable {r : Fin 3 → ℝ} {ρ δ K : ℝ} {F : Coeff ≃ₜ Coeff} {e : Coeff}
    {M : Type} [AddCommGroup M] [TopologicalSpace M] [T2Space M]
    {π : Coeff →+ M} {f : M → M} {a : ℝ}
    {G : Gap r ρ δ K} {H : Chords F r δ} {u : M → ℝ → M}

structure CircleFlow (u : M → ℝ → M) (Φ : M → AddCircle a → M) : Prop where
  continuous : Continuous (fun q : M × AddCircle a => Φ q.1 q.2)
  lift : ∀ x (t : ℝ), Φ x t = u x t
  zero : ∀ x, Φ x 0 = x
  add : ∀ x s t, Φ (Φ x s) t = Φ x (s+t)
  embedded : ∀ x, IsClosedEmbedding (Φ x)

theorem Descends.circle (D : Descends G H π u) (hs : Function.Surjective π)
    (ha : 0 < a) (hp : ∀ x, Function.Periodic (u x) a)
    (he : ∀ x s t, u x s = u x t → ∃ k : ℤ, s - t = k • a) :
    ∃ Φ : M → AddCircle a → M, CircleFlow u Φ := by
  let : Fact (0 < a) := ⟨ha⟩
  let Φ (x : M) : AddCircle a → M := (hp x).lift
  have hl (x : M) (t : ℝ) : Φ x t = u x t := (hp x).lift_coe t
  have hc : Continuous (fun q : M × AddCircle a => Φ q.1 q.2) := by
    have hq : IsOpenQuotientMap (fun t : ℝ => (t : AddCircle a)) :=
      QuotientAddGroup.isOpenQuotientMap_mk
    rw [← (IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff]
    exact D.continuous
  refine ⟨Φ,hc,hl,?_,?_,?_⟩
  · intro x
    exact D.zero hs x
  · intro x s t
    obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective s
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective t
    exact D.add hs x s t
  intro x
  have hφ : Continuous (Φ x) := hc.comp ((continuous_const (y := x)).prodMk continuous_id)
  apply hφ.isClosedEmbedding
  intro s t h
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨k,hk⟩ := he x s t h
  apply sub_eq_zero.mp
  exact (AddCircle.coe_eq_zero_iff a).mpr ⟨k,hk.symm⟩

/-- Product-lattice criterion. No primitive-period condition is imposed
on the horizontal projection of the lattice. -/
theorem Descends.circle_of_lattice (D : Descends G H π u) (hs : Function.Surjective π)
    (hf : Function.Semiconj π F f) (hp : π e = 0)
    (he : ∀ i, r i * e i = e i) (ha : 0 < e 1)
    (hl : ∀ v, π v = 0 → ∃ k : ℤ, v 1 = k • e 1)
    {ε : ℝ} (hε : δ * ‖e‖ < ε) (hinj : ∀ v, π v = 0 → ‖v‖ < ε → v = 0) :
    ∃ Φ : M → AddCircle (e 1) → M, CircleFlow u Φ :=
  D.circle hs ha (D.periodic hs hf hp he hε hinj) (fun x _ _ => D.separation hs hl x)

end
end LedrappierYoung.StrongArc.Cone.Center
