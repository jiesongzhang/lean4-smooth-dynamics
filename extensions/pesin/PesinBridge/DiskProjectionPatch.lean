import PesinBridge.TubeLocal
import PesinBridge.DenseProjection

/-!
# Projection patches on fast disks

Apply the inverse function theorem in the leaf parameter space. A
projection from one fixed countable family is injective on a wide tube
and maps a narrower tube onto a neighborhood of the projected center.
-/

open Filter Topology Set Bundle Manifold
open scoped ContDiff Manifold

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

variable {k du : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    {c : M → E(k)} {A : ℕ → E(k) →L[ℝ] E(du)}

/-- In a nonsingular coordinate chart, one of the chosen projections
composed with an immersion is a local homeomorphism around zero. -/
theorem exists_projected_homeomorph {P : E(du) → M}
    (hP : ContMDiffAt I(du) I(k) 1 P 0)
    (himm : Function.Injective (mfderiv I(du) I(k) P 0))
    (hc : ContMDiffAt I(k) I(k) 1 c (P 0))
    (hinj : Function.Injective (mfderiv I(k) I(k) c (P 0)))
    (hA : ∀ T : E(du) →L[ℝ] E(k), Function.Injective T →
      ∃ n, ∃ e : E(du) ≃L[ℝ] E(du), (A n).comp T = e.toContinuousLinearMap) :
    ∃ (i : ℕ) (g : OpenPartialHomeomorph E(du) E(du)), (0 : E(du)) ∈ g.source ∧
      (g : E(du) → E(du)) = A i ∘ c ∘ P := by
  have hcp : ContDiffAt ℝ 1 (c ∘ P) 0 :=
    contMDiffAt_iff_contDiffAt.mp (hc.comp 0 hP)
  have he (v : E(du)) : fderiv ℝ (c ∘ P) 0 v =
      mfderiv I(k) I(k) c (P 0) (mfderiv I(du) I(k) P 0 v) := by
    have h := mfderiv_comp_apply 0 (hc.mdifferentiableAt one_ne_zero)
      (hP.mdifferentiableAt one_ne_zero) v
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hT : Function.Injective (fderiv ℝ (c ∘ P) 0) := by
    intro v w hvw
    rw [he, he] at hvw
    exact himm (hinj hvw)
  obtain ⟨i, e, hi⟩ := hA _ hT
  have hg : ContDiffAt ℝ 1 (A i ∘ c ∘ P) 0 := (A i).contDiff.contDiffAt.comp 0 hcp
  have hd := (A i).hasFDerivAt.comp 0 (hcp.differentiableAt one_ne_zero).hasFDerivAt
  rw [hi] at hd
  exact ⟨i, hg.toOpenPartialHomeomorph _ hd one_ne_zero,
    hg.mem_toOpenPartialHomeomorph_source hd one_ne_zero, rfl⟩

variable {f : M ≃ M} {t : ℝ} {D : Set M}

/-- The local homeomorphism in parameter space yields injectivity on
a closed tube and coverage of an open neighborhood on a smaller tube.
The radius can be chosen from a countable set. -/
theorem projection_patch_of_homeomorph {P : E(du) → M} {proj : M → E(du)}
    {g : OpenPartialHomeomorph E(du) E(du)}
    (hs : (0 : E(du)) ∈ g.source) (he : (g : E(du) → E(du)) = proj ∘ P)
    (hp : ContinuousAt P 0) (hx : P 0 ∈ interior D)
    (hout : ∃ r > 0, ∀ R : ℝ, 0 < R → R < r → Tube f t R (P 0) ⊆ P '' g.source)
    (hin : ∀ R : ℝ, 0 < R → P ⁻¹' Tube f t R (P 0) ∈ 𝓝 (0 : E(du))) :
    ∃ R : ℚ, 0 < (R : ℝ) ∧ InjOn proj (D ∩ Tube f t (4 * R) (P 0)) ∧
      proj (P 0) ∈ interior (proj '' (D ∩ Tube f t R (P 0))) := by
  obtain ⟨r, hr, hcover⟩ := hout
  obtain ⟨R, hR, hRr⟩ := exists_rat_btwn (show (0 : ℝ) < r / 4 from by positivity)
  have hc := hcover _ (show (0 : ℝ) < 4 * R from by positivity) (by linarith)
  refine ⟨R, hR, ?_, ?_⟩
  · intro y hy z hz hyz
    obtain ⟨u, hu, rfl⟩ := hc hy.2
    obtain ⟨v, hv, rfl⟩ := hc hz.2
    have huv : g u = g v := by rw [he]; exact hyz
    exact congrArg P (g.injOn hu hv huv)
  · have hn : P ⁻¹' (D ∩ Tube f t R (P 0)) ∈ 𝓝 (0 : E(du)) :=
      inter_mem (hp (mem_interior_iff_mem_nhds.mp hx)) (hin _ hR)
    have h := g.image_mem_nhds hs hn
    rw [he] at h
    apply mem_interior_iff_mem_nhds.mpr
    exact mem_of_superset h (fun _ ⟨u, hu, heq⟩ => ⟨P u, hu, heq⟩)

open SmoothDynamics.Pesin RenormalisationCLT.Pesin

variable [IsManifold I(k) ∞ M] [RiemannianBundle (fun x : M => TangentSpace I(k) x)]
    {α : ℝ} {x : M} {L : ImmersedLeaf I(k) M α}

/-- At any regular center inside the chart domain, one of the prescribed
countably many linear maps projects a local piece of the fast disk onto
a neighborhood in Euclidean space. The same projection is one-to-one
on the fourfold tube, with no measurable choice of disk parametrizations. -/
theorem FastDisk.exists_projection_patch (hL : FastDisk I(k) f t x L)
    (hdim : L.dim = du) (hx : x ∈ interior D)
    (hc : ContMDiffAt I(k) I(k) 1 c x) (hinj : Function.Injective (mfderiv I(k) I(k) c x))
    (hA : ∀ T : E(du) →L[ℝ] E(k), Function.Injective T →
      ∃ n, ∃ e : E(du) ≃L[ℝ] E(du), (A n).comp T = e.toContinuousLinearMap) :
    ∃ (i : ℕ) (R : ℚ), 0 < (R : ℝ) ∧
      InjOn (A i ∘ c) (D ∩ Tube f t (4 * R) x) ∧
      (A i ∘ c) x ∈ interior ((A i ∘ c) '' (D ∩ Tube f t R x)) := by
  subst du
  have hcenter : L.param 0 = x := hL.center
  subst x
  obtain ⟨i, g, hs, he⟩ :=
    exists_projected_homeomorph (L.holder.1 0) (L.immersion 0) hc hinj hA
  obtain ⟨_, hctrl, _⟩ := hL.control
  exact ⟨i, projection_patch_of_homeomorph (P := L.param) (proj := A i ∘ c) hs he
    (L.holder.1 0).continuousAt hx
    (tube_subset_image_of_leafControl hctrl (g.open_source.mem_nhds hs))
    (fun _ hr => tube_preimage_mem_of_leafControl hctrl hr)⟩

end InvariantGraphs
