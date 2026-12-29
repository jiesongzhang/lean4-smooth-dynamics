import TheoremBBridge.CLCircle
import TheoremBBridge.CLAxis
import TheoremBBridge.SurfaceWindow

/-!
# Compact center leaves for the lifted perturbation

A primitive lattice vector in the normalized center direction gives one
common parameter period. The circle action is along the leaves. Invariance
under the dynamics concerns its orbits and permits changes of parameter.
-/

open Filter Set Topology

namespace LedrappierYoung.StrongArc.Cone.Center

noncomputable section

variable {M : Type} [AddCommGroup M] [MetricSpace M] {π : Coeff →+ M}
    {F : Coeff ≃ₜ Coeff} {f : M ≃ M} {D : M → Coeff →L[ℝ] Coeff} {p : M → Coeff}
    {r : Fin 3 → ℝ} {a δ γ ε : ℝ}

structure PeriodicFamily (π : Coeff →+ M) (f : M ≃ M) (p : M → Coeff)
    (a : ℝ) (u : M → ℝ → M) : Prop where
  continuous : Continuous (fun q : M × ℝ => u q.1 q.2)
  action : ∃ Φ : M → AddCircle a → M, CircleFlow u Φ
  origin : ∀ x, u x 0 = x
  law : ∀ x s t, u (u x s) t = u x (s+t)
  forward : ∀ x s, ∃ t, f (u x s) = u (f x) t
  backward : ∀ x s, ∃ t, f.symm (u x s) = u (f.symm x) t
  lift : ∀ x : Coeff, ∃ g : ℝ → Coeff, g 0 = x ∧ (∀ t, u (π x) t = π (g t)) ∧
    (∀ t, HasDerivAt g (p (π (g t))) t) ∧ (∀ t, g t 1 = x 1 + t) ∧
    (∀ t, g (t+a) = g t + Pi.single 1 a)
  unique : ∀ g : ℝ → Coeff, ContDiff ℝ 1 g →
    (∀ t, ∃ v : ℝ, deriv g t = v • p (π (g t))) →
    ∀ s t, u (π (g s)) (g t 1 - g s 1) = π (g t)

theorem periodic_family (hπ : IsOpenQuotientMap π) (A : Axis π a)
    (hinj : ∀ v, π v = 0 → ‖v‖ < ε → v = 0)
    (hF : ContDiff ℝ 1 F) (hi : ContDiff ℝ 1 F.symm) (C : CenterJet.Cover π F f D)
    (N : Narrow D r δ γ) (hδ : δ * a < ε) (hc : r 1 = 1)
    (P : Line f D 1 p) : ∃ u, PeriodicFamily π f p a u := by
  have N' := C.narrow N
  have P' := C.line P
  obtain ⟨ρ,K,_,G⟩ := gap_of_narrow N' (by rw [hc,abs_one])
  have H := chords_of_narrow hF N'
  obtain ⟨u,U⟩ := descends G N' P' hF hi H hπ (fun x y h => congrArg p h)
  let e : Coeff := Pi.single 1 a
  have he : e 1 = a := Pi.single_eq_same _ _
  have hn : ‖e‖ = a := by
    rw [max_eq e (j := 1),he,abs_of_pos A.pos]
    intro i
    by_cases h : i = 1
    · rw [h]
    rw [show e i = 0 from Pi.single_eq_of_ne h _,abs_zero]
    exact abs_nonneg _
  have he' (i) : r i * e i = e i := by
    by_cases h : i = 1
    · rw [h,hc,one_mul]
    rw [show e i = 0 from Pi.single_eq_of_ne h _,mul_zero]
  have hb : δ * ‖e‖ < ε := by rwa [hn]
  have hf : Function.Semiconj π F f := C.intertwine
  have ht := commutes_of_lattice (e := e) H N.error.le hf A.period he' hb hinj
  have hperiod (x) : Function.Periodic (u x) a := by
    have h := U.periodic (e := e) hπ.surjective hf A.period he' hb hinj x
    rwa [he] at h
  refine ⟨u,U.continuous,U.circle hπ.surjective A.pos hperiod
    (fun x _ _ => U.separation hπ.surjective A.separation x),
    U.zero hπ.surjective,U.add hπ.surjective,U.maps_leaf hπ.surjective hf,
    U.maps_leaf_inv hπ.surjective C.back,?_,?_⟩
  · intro x
    refine ⟨graph G H x,graph_zero G H x,U.projection x,graph_velocity G N' P' hF H x,
      graph_height G H x,?_⟩
    intro t
    have h := graph_translation G H ht x t
    rwa [he] at h
  intro g hg htan s t
  rw [U.projection,graph_of_C1 G N' P' hF hi H hg htan]

end
end LedrappierYoung.StrongArc.Cone.Center
