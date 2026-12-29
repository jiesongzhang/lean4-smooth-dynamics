import TheoremBBridge.CLMatching
import TheoremBBridge.CLCompact

/-!
# Translation equivariance of the leaf conjugacy

The maps need not commute with deck translations. What matters is that
they act in the same way on the translation group. This gives exact
equivariance of the height-preserving matching homeomorphism.
-/

open Filter Set Topology

namespace LedrappierYoung.StrongArc.Cone.Center.Shadow
noncomputable section

variable {r : Fin 3 → ℝ} {ρ δ K C : ℝ} {F T : Coeff ≃ₜ Coeff}
    {M : Type} [AddCommGroup M] {π : Coeff →+ M}

/-- Here T is a linear model, written as a homeomorphism. -/
structure Deck (π : Coeff →+ M) (F T : Coeff ≃ₜ Coeff) : Prop where
  kernel : ∀ d, π d = 0 ↔ π (T d) = 0
  same : ∀ x d, π d = 0 → F (x+d) = F x + T d
  additive : ∀ x d, T (x+d) = T x + T d

variable (G : Gap r ρ δ K) (A : Chords F r δ) (B : Chords T r δ) (D : Close F T C)
    (L : Deck π F T)

include L in
theorem translated {d : Coeff} (hd : π d = 0) (x : Coeff) (n : ℤ) :
    traj F (x+d) n = traj F x n + traj T d n := by
  have h (k : ℤ) : π (traj T d k) = 0 := by
    induction k using Int.induction_on with
    | zero => rw [traj_zero,hd]
    | succ m ih =>
      rw [← traj_next]
      exact (L.kernel _).mp ih
    | pred m ih =>
      apply (L.kernel _).mpr
      rw [traj_next,sub_add_cancel,ih]
  let Y (k : ℤ) := traj F x k + traj T d k
  have he (k) : F (Y k) = Y (k+1) := by
    unfold Y
    rw [L.same _ _ (h k),traj_next,traj_next]
  have h₀ : Y 0 = x+d := by rw [show Y 0 = traj F x 0 + traj T d 0 from rfl,traj_zero,traj_zero]
  rw [← h₀,← traj_unique he n]

include G A B D L

theorem transfer_deck (x d : Coeff) (hd : π d = 0) :
    transfer G A B D (x+d) = transfer G A B D x + d := by
  have LT : Deck π T T := ⟨L.kernel,fun z w _ => L.additive z w,L.additive⟩
  refine (match_iff G B D (x+d) (transfer G A B D x + d)).mpr ⟨?_,?_⟩
  · obtain ⟨R,hR⟩ := matched G B D x
    refine ⟨R,fun n => ?_⟩
    rw [translated LT hd,translated L hd,add_sub_add_right_eq_sub]
    exact hR n
  change matchPoint G B D x 1 + d 1 = x 1 + d 1
  rw [height]

variable [TopologicalSpace M]

omit G A B D L in
private theorem descend_map (hπ : IsOpenQuotientMap π)
    {P : Coeff → Coeff} (hc : Continuous P)
    (hd : ∀ x d, π d = 0 → P (x+d) = P x + d) :
    ∃ g : M → M, Continuous g ∧ Function.Semiconj π P g := by
  let g (x : M) := π (P (Function.surjInv hπ.surjective x))
  have he : Function.Semiconj π P g := by
    intro x
    let y := Function.surjInv hπ.surjective (π x)
    have hw : π (y-x) = 0 := by
      rw [map_sub,show π y = π x from Function.surjInv_eq hπ.surjective _,sub_self]
    have hh := hd x _ hw
    rw [add_sub_cancel] at hh
    change π (P x) = π (P y)
    rw [hh,map_add,hw,add_zero]
  refine ⟨g,?_,he⟩
  rw [← hπ.continuous_comp_iff,show g ∘ π = π ∘ P from funext fun x => (he x).symm]
  exact hπ.continuous.comp hc

theorem quotient_transfer (hπ : IsOpenQuotientMap π) :
    ∃ E : M ≃ₜ M, Function.Semiconj π (transfer G A B D) E := by
  let U := transfer G A B D
  obtain ⟨g,hg,hg'⟩ := descend_map hπ U.continuous (transfer_deck G A B D L)
  have hv (x d : Coeff) (hd : π d = 0) : U.symm (x+d) = U.symm x + d := by
    apply U.injective
    rw [U.apply_symm_apply,show U (U.symm x+d) = U (U.symm x)+d from
      transfer_deck G A B D L (U.symm x) d hd,U.apply_symm_apply]
  obtain ⟨h,hh,hh'⟩ := descend_map hπ U.symm.continuous hv
  have hi : Function.LeftInverse h g := by
    intro x
    obtain ⟨y,rfl⟩ := hπ.surjective x
    rw [← hg' _,← hh' _,U.symm_apply_apply]
  have hj : Function.RightInverse h g := by
    intro x
    obtain ⟨y,rfl⟩ := hπ.surjective x
    rw [← hh' _,← hg' _,U.apply_symm_apply]
  exact ⟨⟨⟨g,h,hi,hj⟩,hg,hh⟩,hg'⟩

end
end LedrappierYoung.StrongArc.Cone.Center.Shadow

/-!
## Skew-product form over the original linear factor

The same homeomorphism straightens the center flow and conjugates
the dynamics modulo the center translations. No differentiability
of this change of coordinates is claimed.
-/

open Filter Set Topology

namespace LedrappierYoung.StrongArc.Cone.Center
noncomputable section

variable {r : Fin 3 → ℝ} {ρ δ γ K R a : ℝ}
    {F T : Coeff ≃ₜ Coeff} {M : Type} [AddCommGroup M] [MetricSpace M]
    {π : Coeff →+ M} {u : M → ℝ → M} {f : M ≃ M} {g : M → M} {p : M → Coeff}
    {D : M → Coeff →L[ℝ] Coeff}

theorem PeriodicFamily.descends (U : PeriodicFamily π f p a u) (G : Gap r ρ δ K)
    (A : Chords F r δ) (hF : ContDiff ℝ 1 F) (C : CenterJet.Cover π F f D)
    (N : Narrow D r δ γ) (P : Line f D 1 p) : Descends G A π u := by
  have hd := graph_velocity G (C.narrow N) (C.line P) hF A
  refine ⟨U.continuous,fun x t => ?_⟩
  have hs : ContDiff ℝ 1 (graph G A x) := by
    refine contDiff_one_iff_deriv.mpr ⟨fun s => (hd x s).differentiableAt,?_⟩
    rw [show deriv (graph G A x) = (p ∘ π) ∘ graph G A x from
      funext fun s => (hd x s).deriv]
    exact (C.line P).cont.comp (continuous_iff_continuousAt.mpr fun s => (hd x s).continuousAt)
  have ht (s) : ∃ v : ℝ, deriv (graph G A x) s = v • p (π (graph G A x s)) :=
    ⟨1,by rw [one_smul]; exact (hd x s).deriv⟩
  have h := U.unique (graph G A x) hs ht 0 t
  rwa [graph_zero,graph_height,add_sub_cancel_left] at h

namespace Shadow

theorem skew (G : Gap r ρ δ K) (A : Chords F r δ) (B : Chords T r δ)
    (D : Close F T R) (L : Deck π F T) (hπ : IsOpenQuotientMap π)
    (U : Descends G A π u)
    (hf : Function.Semiconj π F f) (hg : Function.Semiconj π T g)
    (hc : ∀ t : ℝ, T (Pi.single 1 t) = Pi.single 1 t) :
    ∃ E : M ≃ₜ M, (∀ x t, E (u x t) = E x + π (Pi.single 1 t)) ∧
      ∀ x, ∃ t : ℝ, E (f x) = g (E x) + π (Pi.single 1 t) := by
  obtain ⟨E,hE⟩ := quotient_transfer G A B D L hπ
  have hT (x : Coeff) (t : ℝ) : graph G B x t = x + Pi.single 1 t := by
    have hs (v : Coeff) : T (v + Pi.single 1 t) = T v + Pi.single 1 t := by
      rw [L.additive,hc]
    refine (graph_iff G B _ _ _).mpr ⟨tracks_of_commutes G.rate G.shrink hs _,?_⟩
    rw [Pi.add_apply,Pi.single_eq_same,add_sub_cancel_left]
  refine ⟨E,?_,?_⟩
  · intro x t
    obtain ⟨v,rfl⟩ := hπ.surjective x
    rw [U.projection,← hE _,← hE v,transfer_flow,hT,map_add]
  intro x
  obtain ⟨v,rfl⟩ := hπ.surjective x
  refine ⟨F v 1 - T (transfer G A B D v) 1,?_⟩
  rw [← hf _,← hE _,← hE v,← hg _,transfer_map,hT,map_add]

end Shadow
end
end LedrappierYoung.StrongArc.Cone.Center

/-!
## Lift conditions from the descended maps

A chosen continuous displacement on the base gives the exact action of
every lift on the lattice, including lifts obtained by a different choice
of the initial point. The discrepancy of two such choices is a constant
lattice vector, proved here by an intermediate value argument.
-/

open Filter Set Topology

namespace LedrappierYoung.StrongArc.Cone.Center.Shadow
noncomputable section

variable {M : Type} [AddCommGroup M] [MetricSpace M]
    {F T : Coeff ≃ₜ Coeff} {π : Coeff →+ M} {f g : M → M}

omit [MetricSpace M] in
private theorem constant_error {ε : ℝ} (hε : 0 < ε)
    (hi : ∀ v, π v = 0 → ‖v‖ < ε → v = 0)
    {w : Coeff → Coeff} (hw : Continuous w) (hp : ∀ x, π (w x) = 0) (x : Coeff) :
    w x = w 0 := by
  have hh (a : Coeff) : π (w a - w 0) = 0 := by rw [map_sub,hp,hp,sub_zero]
  let d (t : ℝ) := ‖w (t • x) - w 0‖
  have hd : Continuous d :=
    ((hw.comp (continuous_id.smul continuous_const)).sub continuous_const).norm
  have h₀ : d 0 = 0 := by simp [d]
  have h₁ : d 1 = ‖w x - w 0‖ := by simp [d]
  by_contra hx
  have he : ε ≤ d 1 := by
    rw [h₁]
    exact le_of_not_gt (fun h => hx (sub_eq_zero.mp (hi _ (hh _) h)))
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (a := (0:ℝ)) (b := 1) zero_le_one hd.continuousOn
    (show ε/2 ∈ Icc (d 0) (d 1) from ⟨by linarith,by linarith⟩)
  have hz := hi _ (hh (t • x)) (show d t < ε by linarith)
  unfold d at ht
  rw [hz,norm_zero] at ht
  linarith

theorem of_displacement [CompactSpace M] (hπ : Continuous π)
    {ε : ℝ} (hε : 0 < ε) (hi : ∀ v, π v = 0 → ‖v‖ < ε → v = 0)
    (hf : Function.Semiconj π F f) (hg : Function.Semiconj π T g)
    (hT : ∀ x d, T (x+d) = T x + T d)
    (hL : ∀ w, π w = 0 ↔ π (T w) = 0)
    {v : M → Coeff} (hv : Continuous v) (hd : ∀ x, π (v x) = f x - g x) :
    Deck π F T ∧ ∃ R, Close F T R := by
  let w (x : Coeff) := F x - T x - v (π x)
  have hw : Continuous w := (F.continuous.sub T.continuous).sub (hv.comp hπ)
  have hp (x : Coeff) : π (w x) = 0 := by
    unfold w
    rw [map_sub,map_sub,hf _,hg _,hd,sub_self]
  have he (x : Coeff) : F x - T x = w 0 + v (π x) :=
    sub_eq_iff_eq_add.mp (constant_error hε hi hw hp x)
  refine ⟨⟨hL,?_,hT⟩,?_⟩
  · intro x d h
    have h' := he (x+d)
    rw [hT x d,map_add π x d,h,add_zero,← he] at h'
    exact sub_eq_iff_eq_add.mp h' |>.trans (by abel)
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((continuous_const (y := w 0)).add hv).continuousOn
  refine ⟨R,fun x => ?_⟩
  rw [norm_sub_rev,he]
  exact hR (π x) (mem_univ _)

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {r : Fin 3 → ℝ} {δ : ℝ}

def model (b : Coeff ≃L[ℝ] W) (A : W ≃L[ℝ] W) : Coeff ≃ₜ Coeff :=
  (b.toHomeomorph.trans A.toHomeomorph).trans b.symm.toHomeomorph

theorem model_apply (b : Coeff ≃L[ℝ] W) (A : W ≃L[ℝ] W) (v : Coeff) :
    b (model b A v) = A (b v) := b.apply_symm_apply _

theorem model_add (b : Coeff ≃L[ℝ] W) (A : W ≃L[ℝ] W) (x d : Coeff) :
    model b A (x+d) = model b A x + model b A d := by
  apply b.injective
  rw [model_apply,map_add,map_add,map_add,model_apply,model_apply]

theorem model_chords (b : Coeff ≃L[ℝ] W) (A : W ≃L[ℝ] W)
    (hA : ∀ i, A (column b i) = r i • column b i) (hδ : 0 ≤ δ) :
    Chords (model b A) r δ := by
  intro v w i
  have h (x : Coeff) : model b A x i = r i * x i :=
    diagonal b A.toContinuousLinearMap hA x i
  rw [h,h,← mul_sub,sub_self,abs_zero]
  exact mul_nonneg hδ (norm_nonneg _)

theorem model_axis (b : Coeff ≃L[ℝ] W) (A : W ≃L[ℝ] W)
    (hA : ∀ i, A (column b i) = r i • column b i) (hc : r 1 = 1) (t : ℝ) :
    model b A (Pi.single 1 t) = Pi.single 1 t := by
  ext i
  rw [show model b A (Pi.single 1 t) i = r i * (Pi.single 1 t : Coeff) i from
    diagonal b A.toContinuousLinearMap hA _ _]
  by_cases hi : i = 1
  · rw [hi,hc,one_mul]
  rw [Pi.single_eq_of_ne hi,mul_zero]

end
end LedrappierYoung.StrongArc.Cone.Center.Shadow

/-!
## Matching a perturbed lift with the diagonal model

Only a continuous displacement of the perturbed base map from the
descended linear map is required. This displacement is supplied by a
local branch of the covering at zero.
-/

open Set Topology

namespace LedrappierYoung.StrongArc.Cone.Center
noncomputable section

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {M : Type} [AddCommGroup M] [MetricSpace M] [CompactSpace M]
    {r : Fin 3 → ℝ} {δ γ ε a : ℝ} {π : W →+ M}
    {F : Coeff ≃ₜ Coeff} {f g : M ≃ M}
    {D : M → Coeff →L[ℝ] Coeff} {p : M → Coeff} {u : M → ℝ → M}

/-- The homeomorphism straightens center leaves and induces the original
linear dynamics modulo the resulting center translations. -/
def Straightens (π : W →+ M) (b : Coeff ≃L[ℝ] W) (f g : M ≃ M)
    (u : M → ℝ → M) : Prop :=
  ∃ E : M ≃ₜ M, (∀ x t, E (u x t) = E x + π (b (Pi.single 1 t))) ∧
    ∀ x, ∃ t : ℝ, E (f x) = g (E x) + π (b (Pi.single 1 t))

omit [CompactSpace M] in
theorem Straightens.fiber {b : Coeff ≃L[ℝ] W} (h : Straightens π b f g u) :
    ∃ E : M ≃ₜ M, ∀ x,
      E '' Set.range (u x) = Set.range (fun t : ℝ => E x + π (b (Pi.single 1 t))) := by
  obtain ⟨E,hE,_⟩ := h
  refine ⟨E,fun x => ?_⟩
  rw [← Set.range_comp]
  exact congrArg Set.range (funext (hE x))

set_option maxHeartbeats 900000 in
theorem straighten (b : Coeff ≃L[ℝ] W) (A : W ≃L[ℝ] W)
    (hA : ∀ i, A (column b i) = r i • column b i) (hc : r 1 = 1)
    (hΓ : ∀ w, π w = 0 ↔ π (A w) = 0) (hg : Function.Semiconj π A g)
    (hπ : IsOpenQuotientMap (projection π b))
    (hε : 0 < ε) (hinj : ∀ v, projection π b v = 0 → ‖v‖ < ε → v = 0)
    {v : M → W} (hv : Continuous v) (hd : ∀ x, π (v x) = f x - g x)
    (hF : ContDiff ℝ 1 F) (C : CenterJet.Cover (projection π b) F f D)
    (N : Narrow D r δ γ) (P : Line f D 1 p) (U : PeriodicFamily (projection π b) f p a u) :
    Straightens π b f g u := by
  let T := Shadow.model b A
  have hT : Function.Semiconj (projection π b) T g := by
    intro x
    change π (b (Shadow.model b A x)) = g (π (b x))
    rw [Shadow.model_apply,hg _]
  have hL (w) : projection π b w = 0 ↔ projection π b (T w) = 0 := by
    change π (b w) = 0 ↔ π (b (Shadow.model b A w)) = 0
    rw [Shadow.model_apply]
    exact hΓ _
  have he (x) : projection π b ((b.symm ∘ v) x) = f x - g x := by
    rw [Function.comp_apply,projection_apply,b.apply_symm_apply,hd]
  obtain ⟨L,R,hR⟩ := Shadow.of_displacement hπ.continuous hε hinj
    (f := f) (F := F) C.intertwine hT (Shadow.model_add b A) hL
    (b.symm.continuous.comp hv) he
  obtain ⟨ρ,K,_,G⟩ := gap_of_narrow (C.narrow N) (by rw [hc,abs_one])
  have B := chords_of_narrow hF (C.narrow N)
  exact Shadow.skew G B (Shadow.model_chords b A hA N.error.le) hR L hπ
    (U.descends G B hF C N P) C.intertwine hT (Shadow.model_axis b A hA hc)

end
end LedrappierYoung.StrongArc.Cone.Center
