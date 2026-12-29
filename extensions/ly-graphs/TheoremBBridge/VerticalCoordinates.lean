import TheoremBBridge.VerticalAffine
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Standard local lifts of a projective bundle

An ordinary tangent trivialization and a choice of one homogeneous
coordinate give the two affine slopes. Both the lifting map and extraction
of slopes are smooth on their natural domains.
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

namespace Affine

variable {M N : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    {proj : N → M} {J : ∀ x : M, TangentSpace I(3) x → N}

local notation "TM" => TangentBundle I(3) M
local notation "AM" => ModelWithCorners.prod I(3) 𝓘(ℝ, V)

/-- Lift a slope to the representative with the pivot coordinate equal to one. -/
def representative (i : M) (m : Fin 3) (p : M × V) : TM :=
  (trivializationAt E(3) TX(3,M) i).toOpenPartialHomeomorph.symm (p.1, pivot m (p.2,1))

/-- The actual bundle chart directed from affine coordinates into N. -/
def parametrization (J : ∀ x : M, TangentSpace I(3) x → N)
    (i : M) (m : Fin 3) : M × V → N :=
  onBundle 3 J ∘ representative i m

theorem representative_eq {i : M} {p : M × V} (hp : p.1 ∈ (chartAt E(3) i).source)
    (m : Fin 3) : representative i m p =
      TotalSpace.mk' E(3) p.1 ((frame 3 i p.1 hp).symm (pivot m (p.2,1))) := by
  let t := trivializationAt E(3) TX(3,M) i
  have ht : p.1 ∈ t.baseSet := hp
  have he : ⇑(frame 3 i p.1 hp).symm = ⇑(t.symmL ℝ p.1) :=
    t.symm_continuousLinearEquivAt_eq ht
  rw [he, t.symmL_apply ht]
  exact (t.mk_symm ht _).symm

theorem representative_ne {i : M} {p : M × V} (hp : p.1 ∈ (chartAt E(3) i).source)
    (m : Fin 3) : (representative i m p).2 ≠ 0 := by
  rw [representative_eq hp]
  exact (frame 3 i _ hp).symm.map_ne_zero_iff.mpr
    ((pivot m).map_ne_zero_iff.mpr (affine_ne_zero p.2))

theorem parametrization_eq {i : M} {p : M × V} (hp : p.1 ∈ (chartAt E(3) i).source)
    (m : Fin 3) : parametrization J i m p = point J i p.1 hp m p.2 := by
  rw [parametrization, Function.comp_apply, representative_eq hp]
  rfl

theorem representative_smooth {i : M} {p : M × V} (hp : p.1 ∈ (chartAt E(3) i).source)
    (m : Fin 3) : ContMDiffAt AM I(3).tangent 2 (representative i m) p := by
  let t := trivializationAt E(3) TX(3,M) i
  have h : ContMDiffAt I(3).tangent I(3).tangent 2 t.toOpenPartialHomeomorph.symm
      (p.1, pivot m (p.2,1)) := t.contMDiffAt_symm (t.mem_target.mpr hp)
  have hG : ContDiff ℝ 2 (fun u : V => pivot m (u,1)) := by fun_prop
  have hg : ContMDiff 𝓘(ℝ, V) I(3) 2 (fun u : V => pivot m (u,1)) :=
    contMDiff_iff_contDiff.mpr hG
  exact h.comp (f := fun q : M × V => (q.1, pivot m (q.2,1))) p
    (contMDiffAt_fst.prodMk ((hg _).comp p contMDiffAt_snd))

/-- Homogeneous coordinates of a tangent vector in the chosen patch. -/
def homogeneous (i : M) (m : Fin 3) (q : TM) : H :=
  (pivot m).symm ((trivializationAt E(3) TX(3,M) i) q).2

theorem homogeneous_eq {i : M} {q : TM} (hq : q.1 ∈ (chartAt E(3) i).source)
    (m : Fin 3) :
    homogeneous i m q = (pivot m).symm (frame 3 i q.1 hq q.2) := by
  unfold homogeneous
  rw [show ⇑(frame 3 i q.1 hq) = _ from
    (trivializationAt E(3) TX(3,M) i).continuousLinearEquivAt_apply ℝ _ hq]

theorem homogeneous_smooth {i : M} {q : TM} (hq : q.1 ∈ (chartAt E(3) i).source)
    (m : Fin 3) : ContMDiffAt I(3).tangent 𝓘(ℝ, H) 2 (homogeneous i m) q := by
  let t := trivializationAt E(3) TX(3,M) i
  have ht : ContMDiffAt I(3).tangent I(3).tangent 2 t q :=
    t.contMDiffAt (t.mem_source.mpr hq)
  have hc : ContMDiff I(3) 𝓘(ℝ,H) 2 (pivot m).symm :=
    contMDiff_iff_contDiff.mpr (pivot m).symm.contDiff
  exact (hc _).comp (f := fun w => (t w).2) q ht.snd

/-- Projection to base and slope coordinates on the selected local chart. -/
def coordinates (i : M) (m : Fin 3) (q : TM) : M × V := (q.1, ratio (homogeneous i m q))

theorem coordinates_smooth {i : M} {q : TM} (hq : q.1 ∈ (chartAt E(3) i).source)
    {m : Fin 3} (hm : (homogeneous i m q).2 ≠ 0) :
    ContMDiffAt I(3).tangent AM 2 (coordinates i m) q := by
  have hproj : ContMDiff I(3).tangent I(3) 2 (TotalSpace.proj : TM → M) :=
    Bundle.contMDiff_proj TX(3,M)
  have hr : ContDiffAt ℝ 2 ratio (homogeneous i m q) :=
    (contDiffAt_snd.inv hm).smul contDiffAt_fst
  have hr' : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,V) 2 ratio (homogeneous i m q) :=
    contMDiffAt_iff_contDiffAt.mpr hr
  exact (hproj _).prodMk (hr'.comp _ (homogeneous_smooth hq m))

theorem coordinates_section
    (hr : ∀ x v, v ≠ 0 → ∀ t : ℝ, t ≠ 0 → J x (t • v) = J x v)
    {i : M} {q : TM} (hq : q.1 ∈ (chartAt E(3) i).source)
    {m : Fin 3} (hm : (homogeneous i m q).2 ≠ 0) :
    parametrization J i m (coordinates i m q) = onBundle 3 J q := by
  have hn : q.2 ≠ 0 := by
    intro he
    rw [homogeneous_eq hq, he, map_zero, map_zero] at hm
    exact hm rfl
  rw [parametrization_eq (p := coordinates i m q) hq]
  change J q.1 ((frame 3 i _ hq).symm (pivot m (ratio (homogeneous i m q),1))) = _
  rw [normalize hm, map_smul, homogeneous_eq hq, ContinuousLinearEquiv.apply_symm_apply,
    map_smul, ContinuousLinearEquiv.symm_apply_apply]
  exact hr _ _ hn _ (inv_ne_zero (by rwa [← homogeneous_eq hq]))

end Affine
end
end LedrappierYoung.Vertical
