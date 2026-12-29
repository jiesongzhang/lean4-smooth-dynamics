import TheoremBBridge.RealProjectivePack
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Smooth projectivization in a global tangent trivialization

Only the two smoothness statements for tangent coordinates are needed.
The statements are proved for the particular smooth frame on the flat
torus. In particular no oriented lift of a tangent line field is used.
-/

open Filter Set Topology Manifold Bundle
open scoped ContDiff Manifold

namespace LedrappierYoung.RealPlane
noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "J" => (ModelWithCorners.prod I(3) 𝓘(ℝ,U))

def vector : E(3) ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by simp [V])

variable {M : Type} [TopologicalSpace M] [ChartedSpace E(3) M]
    [IsManifold I(3) ∞ M]

def base (z : Total M) : M := (pack.symm z).1

def triv (x : M) : TangentSpace I(3) x ≃L[ℝ] V :=
  (tangentSpaceCastModel I(3) x).trans vector

def direction (x : M) (v : TangentSpace I(3) x) : Total M :=
  pack (x, line (triv x v))

def project (p : TangentBundle I(3) M) : Total M :=
  direction p.1 p.2

omit [IsManifold I(3) ∞ M] in
theorem direction_eq (x : M) {v w : TangentSpace I(3) x} (hv : v ≠ 0) (hw : w ≠ 0) :
    direction x v = direction x w ↔ ∃ t : ℝ, t • w = v := by
  have h := same_line ((map_ne_zero_iff _ (triv x).injective).mpr hv)
    ((map_ne_zero_iff _ (triv x).injective).mpr hw)
  rw [direction, direction, pack.injective.eq_iff, Prod.mk.injEq, and_iff_right rfl, h]
  exact exists_congr fun t => by rw [← map_smul, (triv x).injective.eq_iff]

set_option maxHeartbeats 800000 in
theorem smooth_project (hinv : ContMDiff (I(3)).tangent I(3) ∞
    (fun p : TangentBundle I(3) M => tangentSpaceCastModel I(3) p.1 p.2))
    (p : TangentBundle I(3) M) (hp : p.2 ≠ 0) :
    ContMDiffAt (I(3)).tangent I(5) ∞ project p := by
  have hπ : ContMDiff (I(3)).tangent I(3) ∞
      (TotalSpace.proj : TangentBundle I(3) M → M) :=
    Bundle.contMDiff_proj (fun x : M => TangentSpace I(3) x)
  have hv : ContMDiffAt (I(3)).tangent 𝓘(ℝ,V) ∞
      (fun q : TangentBundle I(3) M => triv q.1 q.2) p :=
    (contMDiff_iff_contDiff.mpr vector.contDiff _).comp p (hinv p)
  have hd := (smooth_line ((map_ne_zero_iff _ (triv p.1).injective).mpr hp)).comp p hv
  exact (smooth_pack _).comp p ((hπ p).prodMk hd)

set_option maxHeartbeats 1200000 in
theorem smooth_section (hframe : ContMDiff ((I(3)).prod I(3)) (I(3)).tangent ∞
    (fun p : M × E(3) =>
      (⟨p.1,(tangentSpaceCastModel I(3) p.1).symm p.2⟩ : TangentBundle I(3) M)))
    (z : Total M) :
    ∃ s : Total M → TangentBundle I(3) M, ContMDiffAt I(5) (I(3)).tangent ∞ s z ∧
      ∀ᶠ y in 𝓝 z, (s y).2 ≠ 0 ∧ project (s y) = y := by
  obtain ⟨u,hu,he⟩ := local_representative (pack.symm z).2
  let v := fun y : Total M => u (pack.symm y).2
  let s := fun y : Total M =>
    (⟨base y, (triv (base y)).symm (v y)⟩ : TangentBundle I(3) M)
  have hf := (smooth_unpack z).snd
  have hv := hu.comp z hf
  have hw := (contMDiff_iff_contDiff.mpr vector.symm.contDiff _).comp z hv
  refine ⟨s, (hframe _).comp z ((smooth_unpack z).fst.prodMk hw), ?_⟩
  filter_upwards [hf.continuousAt.eventually he] with y hy
  have hn : v y ≠ 0 := hy.1
  refine ⟨(map_ne_zero_iff _ (triv (base y)).symm.injective).mpr hn, ?_⟩
  change pack (base y, line (triv (base y) ((triv (base y)).symm (v y)))) = y
  rw [ContinuousLinearEquiv.apply_symm_apply, show line (v y) = (pack.symm y).2 from hy.2]
  exact pack.apply_symm_apply y

end
end LedrappierYoung.RealPlane
