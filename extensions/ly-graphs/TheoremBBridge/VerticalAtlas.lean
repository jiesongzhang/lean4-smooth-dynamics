import TheoremBBridge.VerticalCoordinates
import TheoremBBridge.VerticalHolderLift

/-!
# The ordinary projective atlas suffices

Identify the fiber over each x with the actual projectivization of TₓM.
For the geometric input it suffices to know that the standard affine
parametrizations in tangent trivializations are C² local diffeomorphisms.
The regularity of the quotient map and smooth local lifts follow.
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
    [MetricSpace N] [ChartedSpace E(5) N]
    {proj : N → M} {J : ∀ x : M, TangentSpace I(3) x → N}

local notation "TM" => TangentBundle I(3) M
local notation "AM" => ModelWithCorners.prod I(3) 𝓘(ℝ, V)

/-- Standard projective coordinates, required only in the preferred chart
at each base point and at each of the three choices of pivot. -/
def Atlas (J : ∀ x : M, TangentSpace I(3) x → N) : Prop :=
  ∀ x m u, IsLocalDiffeomorphAt AM I(5) 2 (parametrization J x m) (x,u)

private theorem coordinates_exist (q : TM) (hq : q.2 ≠ 0) :
    ∃ m, (homogeneous q.1 m q).2 ≠ 0 := by
  have hx := mem_chart_source E(3) q.1
  obtain ⟨m, hm⟩ := exists_pivot ((frame 3 q.1 q.1 hx).map_ne_zero_iff.mpr hq)
  exact ⟨m, by rw [homogeneous_eq hx]; exact hm⟩

theorem Atlas.smooth (h : Atlas J)
    (hr : ∀ x v, v ≠ 0 → ∀ t : ℝ, t ≠ 0 → J x (t • v) = J x v)
    (q : TM) (hq : q.2 ≠ 0) : ContMDiffAt I(3).tangent I(5) 2 (onBundle 3 J) q := by
  have hx := mem_chart_source E(3) q.1
  obtain ⟨m, hm⟩ := coordinates_exist q hq
  have hs := coordinates_smooth hx hm
  have hu : ContMDiffAt AM I(5) 2 (parametrization J q.1 m) (coordinates q.1 m q) :=
    (h _ _ _).contMDiffAt
  apply (hu.comp (f := coordinates q.1 m) q hs).congr_of_eventuallyEq
  have hp : ContMDiff I(3).tangent I(3) 2 (TotalSpace.proj : TM → M) :=
    Bundle.contMDiff_proj TX(3,M)
  have hb := (homogeneous_smooth hx m).continuousAt.snd.eventually (eventually_ne_nhds hm)
  filter_upwards [(hp.continuous.tendsto q) ((chartAt E(3) q.1).open_source.mem_nhds hx), hb]
    with p hp' hp''
  exact (coordinates_section hr hp' hp'').symm

private theorem Atlas.section_at (h : Atlas J) (x : M) (m : Fin 3) (u : V) :
    let z := parametrization J x m (x,u)
    ∃ s : N → TM, ContMDiffAt I(5) I(3).tangent 2 s z ∧
      ∀ᶠ y in 𝓝 z, (s y).2 ≠ 0 ∧ onBundle 3 J (s y) = y := by
  intro z
  let e := (h x m u).localInverse
  have he : ContMDiffAt I(5) AM 2 e z := (h x m u).contMDiffAt_localInverse
  have heq : e z = (x,u) := (h x m u).localInverse_left_inv (h x m u).localInverse_mem_target
  have hx : (e z).1 ∈ (chartAt E(3) x).source := by rw [heq]; exact mem_chart_source _ _
  refine ⟨representative x m ∘ e, (representative_smooth hx m).comp _ he, ?_⟩
  filter_upwards [he.continuousAt.fst ((chartAt E(3) x).open_source.mem_nhds hx),
    (h x m u).localInverse_eventuallyEq_right] with y hy hy'
  exact ⟨representative_ne (p := e y) hy m, hy'⟩

theorem Atlas.model (h : Atlas J) (ho : ∀ x v, v ≠ 0 → proj (J x v) = x)
    (he : ∀ x v w, v ≠ 0 → w ≠ 0 → (J x v = J x w ↔ ∃ t : ℝ, t • w = v))
    (hs : ∀ z, ∃ v : TangentSpace I(3) (proj z), v ≠ 0 ∧ J (proj z) v = z) :
    ProjectiveModel 5 3 2 proj J := by
  have hr (x : M) (v : TangentSpace I(3) x) (hv : v ≠ 0) (t : ℝ) (ht : t ≠ 0) :
      J x (t • v) = J x v := (he x _ v (smul_ne_zero ht hv) hv).mpr ⟨t, rfl⟩
  refine ⟨by decide, ho, he, h.smooth hr, ?_⟩
  intro z
  obtain ⟨v, hv, hz⟩ := hs z
  let q : TM := ⟨proj z, v⟩
  obtain ⟨m, hm⟩ := coordinates_exist q hv
  have hz' : parametrization J (proj z) m (coordinates (proj z) m q) = z :=
    (coordinates_section hr (mem_chart_source _ _) hm).trans hz
  exact hz' ▸ h.section_at (proj z) m (coordinates (proj z) m q).2

end Affine

open InvariantGraphs.ExampleVertical InvariantGraphs.ExampleProjective

/-- Identification of every fiber with the genuine space of tangent lines. -/
abbrev LineFibers {M N : Type} [MetricSpace M] [ChartedSpace E(3) M] (proj : N → M) :=
  ∀ x : M, Projectivization ℝ (TangentSpace I(3) x) ≃ {z : N // proj z = x}

namespace LineFibers

variable {M N : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    {proj : N → M}

/-- Extend arbitrarily at zero by the last coordinate axis. -/
def ray (Q : LineFibers proj) (x : M) (v : TangentSpace I(3) x) : N := by
  classical
  let e := (frame 3 x x (mem_chart_source E(3) x)).symm
  exact (Q x (if hv : v ≠ 0 then Projectivization.mk ℝ v hv else
    Projectivization.mk ℝ (e (pivot 2 ((0 : V),1)))
      (e.map_ne_zero_iff.mpr ((pivot 2).map_ne_zero_iff.mpr (affine_ne_zero 0))))).val

theorem ray_eq (Q : LineFibers proj) {x : M} {v : TangentSpace I(3) x} (hv : v ≠ 0) :
    ray Q x v = (Q x (Projectivization.mk ℝ v hv)).val := by
  simp [ray, hv]

theorem same_line (Q : LineFibers proj) (x : M) (v w : TangentSpace I(3) x)
    (hv : v ≠ 0) (hw : w ≠ 0) :
    ray Q x v = ray Q x w ↔ ∃ t : ℝ, t • w = v := by
  rw [ray_eq Q hv, ray_eq Q hw, Subtype.val_inj, (Q x).injective.eq_iff,
    Projectivization.mk_eq_mk_iff']

theorem cover (Q : LineFibers proj) (z : N) :
    ∃ v : TangentSpace I(3) (proj z), v ≠ 0 ∧ ray Q (proj z) v = z := by
  let l := (Q (proj z)).symm ⟨z, rfl⟩
  refine ⟨l.rep, l.rep_ne_zero, ?_⟩
  rw [ray_eq Q l.rep_ne_zero, l.mk_rep]
  exact congrArg Subtype.val ((Q (proj z)).apply_symm_apply ⟨z, rfl⟩)

variable [MetricSpace N] [ChartedSpace E(5) N]

/-- The only smooth input is the standard atlas. All identifications of
rays and all coverage properties follow from the fiber equivalences. -/
theorem model (Q : LineFibers proj) (h : Affine.Atlas (ray Q)) :
    ProjectiveModel 5 3 2 proj (ray Q) := by
  refine h.model ?_ (same_line Q) (cover Q)
  intro x v hv
  rw [ray_eq Q hv]
  exact (Q x _).property

end LineFibers

end
end LedrappierYoung.Vertical
