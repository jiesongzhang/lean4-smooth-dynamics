import PesinBridge.DiskProjectionPatch

/-!
# Aligned coordinates for the projection of a fast disk

Given a frame and a tangent injection, perturb the inverse frame in
the first component along a left inverse of the injection. Only finitely
many real parameters can make the projected tangent singular. Openness
then allows one fixed countable family of coordinates for all points.
-/

open Filter Topology Set TopologicalSpace Bundle Manifold
open scoped ContDiff Manifold

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

section Linear

variable {E U S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The projection can be made nonsingular in every open neighborhood of a given map. -/
private theorem exists_regular_projection (P : E →L[ℝ] (U × S)) (T : U →L[ℝ] E)
    (hT : Function.Injective T) {V : Set (E →L[ℝ] (U × S))} (hV : V ∈ 𝓝 P) :
    ∃ Q ∈ V, (((ContinuousLinearMap.fst ℝ U S).comp Q).comp T).IsInvertible := by
  obtain ⟨L, hL⟩ := T.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT)
  have hLT (x : U) : L (T x) = x := DFunLike.congr_fun hL x
  let F := ContinuousLinearMap.fst ℝ U S
  let R := (ContinuousLinearMap.inl ℝ U S).comp L.toContinuousLinearMap
  let Q (r : ℝ) := P - r • R
  let B := (F.comp P).comp T
  have hc : Continuous Q := continuous_const.sub (continuous_id.smul continuous_const)
  have h0 : Q 0 = P := by simp [Q]
  have hn : Q ⁻¹' V ∈ 𝓝 (0 : ℝ) := hc.continuousAt.preimage_mem_nhds (h0.symm ▸ hV)
  obtain ⟨r, hr, hr'⟩ := (infinite_of_mem_nhds 0 hn).exists_notMem_finite
    (Module.End.finite_hasEigenvalue B.toLinearMap)
  let A := (F.comp (Q r)).comp T
  have he (x : U) : A x = B x - r • x := by
    change (P (T x)).1 - r • L (T x) = _
    rw [hLT]
    rfl
  have hi : Function.Injective A := by
    intro x y hxy
    by_contra h
    have hz : A (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    rw [he, sub_eq_zero] at hz
    exact hr' (Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hz, sub_ne_zero.mpr h⟩))
  exact ⟨Q r, hr, (LinearEquiv.ofInjectiveEndo A.toLinearMap hi).toContinuousLinearEquiv, rfl⟩

/-- Dense families permit simultaneous alignment and transversality. -/
private theorem aligned_of_dense {Q : ℕ → E →L[ℝ] (U × S)} (hQ : DenseRange Q)
    (J : (U × S) ≃L[ℝ] E) (T : U →L[ℝ] E) (hT : Function.Injective T) :
    ∃ i, (Q i).IsInvertible ∧
      ‖(Q i).comp J.toContinuousLinearMap - ContinuousLinearMap.id ℝ (U × S)‖ ≤ 1 / 4 ∧
      ∃ e : U ≃L[ℝ] U, ((ContinuousLinearMap.fst ℝ U S).comp (Q i)).comp T =
        e.toContinuousLinearMap := by
  let := FiniteDimensional.completeSpace ℝ E
  let := FiniteDimensional.completeSpace ℝ U
  let V := {P : E →L[ℝ] (U × S) | P.IsInvertible ∧
    ‖P.comp J.toContinuousLinearMap - ContinuousLinearMap.id ℝ (U × S)‖ < 1 / 4}
  have hc : Continuous (fun P : E →L[ℝ] (U × S) =>
      ‖P.comp J.toContinuousLinearMap - ContinuousLinearMap.id ℝ (U × S)‖) :=
    ((continuous_id.clm_comp continuous_const).sub continuous_const).norm
  have ho : IsOpen V := ContinuousLinearMap.isOpen_setOfPred_isInvertible.inter
    (isOpen_lt hc (continuous_const (y := (1:ℝ) / 4)))
  have hJ : J.symm.toContinuousLinearMap ∈ V := by
    have hinv : J.symm.toContinuousLinearMap.comp J.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (U × S) := ContinuousLinearMap.ext fun x => J.symm_apply_apply x
    refine ⟨⟨J.symm, rfl⟩, ?_⟩
    rw [hinv, sub_self, norm_zero]
    norm_num
  let W := {P : E →L[ℝ] (U × S) |
    (((ContinuousLinearMap.fst ℝ U S).comp P).comp T).IsInvertible}
  have hw : IsOpen W :=
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
      (show Continuous (fun P : E →L[ℝ] (U × S) =>
        ((ContinuousLinearMap.fst ℝ U S).comp P).comp T) from
        (continuous_const.clm_comp continuous_id).clm_comp continuous_const)
  obtain ⟨P, hP, hreg⟩ := exists_regular_projection J.symm.toContinuousLinearMap T hT
    (ho.mem_nhds hJ)
  obtain ⟨i, ⟨hi, hdist⟩, e, he⟩ := hQ.exists_mem_open (ho.inter hw) ⟨P, hP, hreg⟩
  exact ⟨i, hi, hdist.le, e, he.symm⟩

end Linear

/-- A single countable family of coordinates works for every frame
and every tangent injection of the prescribed dimensions. -/
theorem exists_aligned_projection_family (k du ds : ℕ) :
    ∃ Q : ℕ → E(k) →L[ℝ] (E(du) × E(ds)),
      ∀ J : (E(du) × E(ds)) ≃L[ℝ] E(k), ∀ T : E(du) →L[ℝ] E(k), Function.Injective T →
        ∃ i, (Q i).IsInvertible ∧
          ‖(Q i).comp J.toContinuousLinearMap - ContinuousLinearMap.id ℝ (E(du) × E(ds))‖ ≤ 1 / 4 ∧
          ∃ e : E(du) ≃L[ℝ] E(du), ((ContinuousLinearMap.fst ℝ E(du) E(ds)).comp (Q i)).comp T =
            e.toContinuousLinearMap :=
  ⟨denseSeq _, aligned_of_dense (denseRange_denseSeq _)⟩

open SmoothDynamics.Pesin RenormalisationCLT.Pesin

variable {k du ds : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I(k) x)]
    {α t : ℝ} {f : M ≃ M} {x : M} {D : Set M} {L : ImmersedLeaf I(k) M α}
    {c : M → E(k)} {Q : ℕ → E(k) →L[ℝ] (E(du) × E(ds))}

/-- The projection can be chosen in the prescribed countable family
with the full coordinate change close to the identity in the given frame. -/
theorem FastDisk.exists_aligned_patch (hL : FastDisk I(k) f t x L)
    (hdim : L.dim = du) (hx : x ∈ interior D)
    (hc : ContMDiffAt I(k) I(k) 1 c x) (hinj : Function.Injective (mfderiv I(k) I(k) c x))
    (J : (E(du) × E(ds)) ≃L[ℝ] E(k))
    (hQ : ∀ J : (E(du) × E(ds)) ≃L[ℝ] E(k), ∀ T : E(du) →L[ℝ] E(k), Function.Injective T →
        ∃ i, (Q i).IsInvertible ∧
          ‖(Q i).comp J.toContinuousLinearMap - ContinuousLinearMap.id ℝ (E(du) × E(ds))‖ ≤ 1 / 4 ∧
          ∃ e : E(du) ≃L[ℝ] E(du), ((ContinuousLinearMap.fst ℝ E(du) E(ds)).comp (Q i)).comp T =
            e.toContinuousLinearMap) :
    ∃ (i : ℕ) (R : ℚ), (Q i).IsInvertible ∧
      ‖(Q i).comp J.toContinuousLinearMap - ContinuousLinearMap.id ℝ (E(du) × E(ds))‖ ≤ 1 / 4 ∧
      0 < (R : ℝ) ∧ InjOn (fun z => (Q i (c z)).1) (D ∩ Tube f t (4 * R) x) ∧
      (Q i (c x)).1 ∈ interior ((fun z => (Q i (c z)).1) '' (D ∩ Tube f t R x)) := by
  classical
  let good (i : ℕ) := (Q i).IsInvertible ∧
    ‖(Q i).comp J.toContinuousLinearMap - ContinuousLinearMap.id ℝ (E(du) × E(ds))‖ ≤ 1 / 4
  let T₀ := J.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E(du) E(ds))
  have ht : Function.Injective T₀ := fun _ _ he => congrArg Prod.fst (J.injective he)
  obtain ⟨i₀, hi₀, hh₀, _⟩ := hQ J T₀ ht
  let pick (i : ℕ) := if good i then i else i₀
  have hp (i : ℕ) : good (pick i) := by
    unfold pick
    split
    · assumption
    · exact ⟨hi₀, hh₀⟩
  let A (i : ℕ) := (ContinuousLinearMap.fst ℝ E(du) E(ds)).comp (Q (pick i))
  have hA (T : E(du) →L[ℝ] E(k)) (hT : Function.Injective T) :
      ∃ n, ∃ e : E(du) ≃L[ℝ] E(du), (A n).comp T = e.toContinuousLinearMap := by
    obtain ⟨i, hi, hh, e, he⟩ := hQ J T hT
    refine ⟨i, e, ?_⟩
    unfold A pick
    rw [ite_eq_left (show good i from ⟨hi, hh⟩)]
    exact he
  obtain ⟨i, R, hr, hin, him⟩ := hL.exists_projection_patch hdim hx hc hinj hA
  exact ⟨pick i, R, (hp i).1, (hp i).2, hr, hin, him⟩

end InvariantGraphs
