import TheoremBBridge.VerticalModel

/-!
# Affine coordinates for the actual projectivized derivative

At source and target use any tangent trivializations coming from manifold
charts. Each has three affine patches, obtained by choosing a nonzero
coordinate as denominator. The action is given by the ordinary derivative
of the base chart representative followed by division by the new pivot.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

open scoped ContDiff
open InvariantGraphs.ExampleVertical InvariantGraphs.ExampleProjective

/-- Place the distinguished homogeneous coordinate at the pivot. -/
def pivot (i : Fin 3) : H ≃L[ℝ] E(3) :=
  let σ := Equiv.swap i 2
  let L : H ≃ₗ[ℝ] E(3) :=
    { toFun := fun p => WithLp.toLp 2 (fun j => ![p.1.1, p.1.2, p.2] (σ j))
      invFun := fun v => ((v (σ 0), v (σ 1)), v (σ 2))
      left_inv := by
        intro p
        simp [σ]
      right_inv := by
        intro v
        ext j
        change ![v (σ 0), v (σ 1), v (σ 2)] (σ j) = v j
        have he : ![v (σ 0), v (σ 1), v (σ 2)] = fun k => v (σ k) := by
          funext k
          fin_cases k <;> rfl
        rw [he]
        simp [σ]
      map_add' := by
        intro p q
        ext j
        change ![p.1.1 + q.1.1, p.1.2 + q.1.2, p.2 + q.2] (σ j) =
          ![p.1.1, p.1.2, p.2] (σ j) + ![q.1.1, q.1.2, q.2] (σ j)
        generalize σ j = k
        fin_cases k <;> rfl
      map_smul' := by
        intro t p
        ext j
        change ![t * p.1.1, t * p.1.2, t * p.2] (σ j) = t * ![p.1.1, p.1.2, p.2] (σ j)
        generalize σ j = k
        fin_cases k <;> rfl }
  L.toContinuousLinearEquiv

theorem pivot_snd (i : Fin 3) (v : E(3)) : ((pivot i).symm v).2 = v i := by
  change v ((Equiv.swap i 2) 2) = v i
  rw [Equiv.swap_apply_right]

theorem exists_pivot {v : E(3)} (hv : v ≠ 0) : ∃ i : Fin 3, ((pivot i).symm v).2 ≠ 0 := by
  by_contra! h
  apply hv
  ext i
  rw [← pivot_snd i v, h]
  rfl

variable {k : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(k) M] [IsManifold I(k) 1 M]

/-- Tangent coordinates in a fixed local trivialization. -/
def frame (k : ℕ) {M : Type} [MetricSpace M] [ChartedSpace E(k) M] [IsManifold I(k) 1 M]
    (i x : M) (hx : x ∈ (chartAt E(k) i).source) : TangentSpace I(k) x ≃L[ℝ] E(k) :=
  (trivializationAt E(k) TX(k,M) i).continuousLinearEquivAt ℝ x hx

/-- The local trivialization gives precisely the ordinary derivative
of the base map in these charts. -/
theorem coordinate_matrix {f : M → M} (hf : ContMDiff I(k) I(k) 1 f)
    (i j x : M) (hx : x ∈ (chartAt E(k) i).source) (hy : f x ∈ (chartAt E(k) j).source) :
    fderiv ℝ ((chartAt E(k) j) ∘ f ∘ (chartAt E(k) i).symm) (chartAt E(k) i x) =
      (frame k j (f x) hy).toContinuousLinearMap ∘L mfderiv I(k) I(k) f x ∘L
        (frame k i x hx).symm.toContinuousLinearMap := by
  have hs : MDifferentiableAt I(k) I(k) (chartAt E(k) i).symm (chartAt E(k) i x) :=
    (mdifferentiable_chart _).symm.mdifferentiableAt ((chartAt E(k) i).map_source hx)
  have ht : MDifferentiableAt I(k) I(k) (chartAt E(k) j)
      ((f ∘ (chartAt E(k) i).symm) (chartAt E(k) i x)) := by
    rw [Function.comp_apply, (chartAt E(k) i).left_inv hx]
    exact (mdifferentiable_chart _).mdifferentiableAt hy
  have h := (ht.hasMFDerivAt.comp _
    (((hf.mdifferentiable one_ne_zero) _).hasMFDerivAt.comp _ hs.hasMFDerivAt)).hasFDerivAt
  unfold frame
  erw [Trivialization.coe_continuousLinearEquivAt_eq',
    Trivialization.symm_continuousLinearEquivAt_eq',
    TangentBundle.continuousLinearMapAt_trivializationAt hy,
    TangentBundle.symmL_trivializationAt hx, ModelWithCorners.range_eq_univ, mfderivWithin_univ]
  iterate 2 rw [Function.comp_apply, (chartAt E(k) i).left_inv hx] at h
  apply HasFDerivAt.fderiv
  exact h

namespace Affine

variable {X N : Type} [MetricSpace X] [ChartedSpace E(3) X] [IsManifold I(3) 1 X]
    {J : ∀ x : X, TangentSpace I(3) x → N} {f : X ≃ X} {F : N ≃ N}

/-- The two ordinary affine coordinates, given a nonzero last coordinate. -/
def ratio (v : H) : V := v.2⁻¹ • v.1

theorem normalize {p : H} (hp : p.2 ≠ 0) : (ratio p, (1 : ℝ)) = p.2⁻¹ • p :=
  Prod.ext rfl (inv_mul_cancel₀ hp).symm

/-- The affine line of slope u in a fixed tangent trivialization. -/
def point (J : ∀ x : X, TangentSpace I(3) x → N)
    (i x : X) (hx : x ∈ (chartAt E(3) i).source) (m : Fin 3) (u : V) : N :=
  J x ((frame 3 i x hx).symm (pivot m (u,1)))

/-- Homogeneous coordinates after the derivative of the base chart map. -/
def image (f : X → X) (i j x : X) (m n : Fin 3) (u : V) : H :=
  (pivot n).symm (fderiv ℝ ((chartAt E(3) j) ∘ f ∘ (chartAt E(3) i).symm)
    (chartAt E(3) i x) (pivot m (u,1)))

theorem image_eq (hf : ContMDiff I(3) I(3) 1 f)
    {i j x : X} (hx : x ∈ (chartAt E(3) i).source) (hy : f x ∈ (chartAt E(3) j).source)
    (m n : Fin 3) (u : V) :
    image f i j x m n u =
      (pivot n).symm (frame 3 j (f x) hy (mfderiv I(3) I(3) f x
        ((frame 3 i x hx).symm (pivot m (u,1))))) := by
  unfold image
  rw [coordinate_matrix hf i j x hx hy]
  rfl

theorem exists_target_pivot (hf : ContMDiff I(3) I(3) 1 f) (hi : ContMDiff I(3) I(3) 1 f.symm)
    {i j x : X} (hx : x ∈ (chartAt E(3) i).source) (hy : f x ∈ (chartAt E(3) j).source)
    (m : Fin 3) (u : V) : ∃ n, (image f i j x m n u).2 ≠ 0 := by
  have hn := (frame 3 i x hx).symm.map_ne_zero_iff.mpr
    ((pivot m).map_ne_zero_iff.mpr (affine_ne_zero u))
  have hn' := (map_ne_zero_iff _ (tangent_injective hf hi x)).mpr hn
  obtain ⟨n, h⟩ := exists_pivot ((frame 3 j (f x) hy).map_ne_zero_iff.mpr hn')
  exact ⟨n, by rw [image_eq hf hx hy]; exact h⟩

variable [MetricSpace N] [ChartedSpace E(5) N] {proj : N → X}
    [RiemannianBundle TX(3,X)] [IsManifold I(3) ∞ X]

theorem point_ratio (P : ProjectiveBundle 5 3 proj J)
    {i x : X} (hx : x ∈ (chartAt E(3) i).source)
    {v : TangentSpace I(3) x} (hv : v ≠ 0) {m : Fin 3}
    (hm : ((pivot m).symm (frame 3 i x hx v)).2 ≠ 0) :
    point J i x hx m (ratio ((pivot m).symm (frame 3 i x hx v))) = J x v := by
  unfold point
  rw [normalize hm, map_smul, ContinuousLinearEquiv.apply_symm_apply, map_smul,
    ContinuousLinearEquiv.symm_apply_apply]
  exact P.scale _ _ hv _ (inv_ne_zero hm)

/-- Every point over the base patch has an affine representative. -/
theorem exists_source_pivot (P : ProjectiveBundle 5 3 proj J)
    {i : X} (z : N) (hz : proj z ∈ (chartAt E(3) i).source) :
    ∃ m u, point J i (proj z) hz m u = z := by
  obtain ⟨v, hv, he⟩ := P.cover z
  obtain ⟨m, hm⟩ := exists_pivot ((frame 3 i _ hz).map_ne_zero_iff.mpr hv)
  exact ⟨m, _, (point_ratio P hz hv hm).trans he⟩

/-- The induced action is the fractional linear map from the derivative
matrix in the source and target charts. -/
theorem action (P : ProjectiveBundle 5 3 proj J)
    (hf : ContMDiff I(3) I(3) 1 f) (hi : ContMDiff I(3) I(3) 1 f.symm)
    (h : RayAction 3 F f J)
    {i j x : X} (hx : x ∈ (chartAt E(3) i).source) (hy : f x ∈ (chartAt E(3) j).source)
    (m n : Fin 3) (u : V) (hn : (image f i j x m n u).2 ≠ 0) :
    F (point J i x hx m u) = point J j (f x) hy n (ratio (image f i j x m n u)) := by
  have hv := (frame 3 i x hx).symm.map_ne_zero_iff.mpr
    ((pivot m).map_ne_zero_iff.mpr (affine_ne_zero u))
  have hw := (map_ne_zero_iff _ (tangent_injective hf hi x)).mpr hv
  rw [image_eq hf hx hy] at hn ⊢
  exact (h x _ hv).trans (point_ratio P hy hw hn).symm

/-- The formula works in a pair of patches for every point of the total space. -/
theorem covers_action (P : ProjectiveBundle 5 3 proj J)
    (hf : ContMDiff I(3) I(3) 1 f) (hi : ContMDiff I(3) I(3) 1 f.symm)
    (h : RayAction 3 F f J)
    {i j : X} (z : N) (hx : proj z ∈ (chartAt E(3) i).source)
    (hy : f (proj z) ∈ (chartAt E(3) j).source) :
    ∃ m n u, point J i (proj z) hx m u = z ∧
      (image f i j (proj z) m n u).2 ≠ 0 ∧
      F z = point J j (f (proj z)) hy n (ratio (image f i j (proj z) m n u)) := by
  obtain ⟨m, u, hu⟩ := exists_source_pivot P z hx
  obtain ⟨n, hn⟩ := exists_target_pivot hf hi hx hy m u
  exact ⟨m, n, u, hu, hn, (congrArg F hu.symm).trans (action P hf hi h hx hy m n u hn)⟩

end Affine
end
end LedrappierYoung.Vertical
