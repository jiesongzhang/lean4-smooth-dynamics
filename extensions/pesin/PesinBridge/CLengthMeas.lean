import PesinBridge.CLength
import Mathlib.Topology.Compactness.Compact

/-!
# Compact tests for the existence of paths

The witness space of all functions into a compact ambient space is
compact in its product topology. Simultaneous Lipschitz constraints for
all past iterates are closed in that topology, even with a continuum
of evaluations.
-/

open Set Filter Topology Metric

namespace InvariantGraphs

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X ≃ X}
  {φ : X → Y} {t L r : ℝ} {x y : X}

/-- A Lipschitz path in the distance given by the backward tubes. -/
def TubePath (f : X ≃ X) (t L : ℝ) (x y : X) : Prop :=
  ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
    ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, γ v ∈ Tube f t (L * dist u v) (γ u)

theorem TubePath.mem_leafBall (h : TubePath f t L x y) (hl : L < r) :
    y ∈ leafBall f t r x := by
  obtain ⟨γ, hx, hy, hγ⟩ := h
  have hle (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      dist (γ u) (γ v) ≤ L * dist u v := by simpa using hγ u hu v hv 0
  have hL : 0 ≤ L := by
    simpa using dist_nonneg.trans
      (hle 0 (left_mem_Icc.mpr zero_le_one) 1 (right_mem_Icc.mpr zero_le_one))
  refine ⟨γ,hx,hy,⟨L,hL,hl,hle⟩,?_⟩
  intro u hu R hR
  have hcont : ContinuousAt (fun v => L * dist u v) u := by fun_prop
  have hs : ∀ᶠ v in 𝓝 u, L * dist u v < R := hcont.eventually_lt_const (by simpa)
  filter_upwards [self_mem_nhdsWithin, hs.filter_mono nhdsWithin_le_nhds] with v hv hv'
  exact fun i => (hγ u hu v hv i).trans
    (mul_le_mul_of_nonneg_right hv'.le (Real.exp_pos _).le)

variable [CompactSpace X]

theorem isClosed_TubePath (hf : Continuous f.symm) (t L : ℝ) :
    IsClosed {p : X × X | TubePath f t L p.1 p.2} := by
  let s := {p : (X × X) × (ℝ → X) | p.2 0 = p.1.1 ∧ p.2 1 = p.1.2 ∧
    ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, p.2 v ∈ Tube f t (L * dist u v) (p.2 u)}
  have hs : IsClosed s := by
    simp only [s, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter ?_)
    refine isClosed_iInter fun u => isClosed_iInter fun _ =>
      isClosed_iInter fun v => isClosed_iInter fun _ => ?_
    exact (isClosed_tube hf t (L * dist u v)).preimage
      (show Continuous (fun p : (X × X) × (ℝ → X) => (p.2 u,p.2 v)) by fun_prop)
  convert (hs.isCompact.image continuous_fst).isClosed using 1
  ext p
  simp only [mem_ofPred_eq, mem_image, Prod.exists, s, TubePath]
  aesop

theorem isClosed_TubePath_far (hf : Continuous f.symm) (hφ : Continuous φ) (t L b : ℝ) :
    IsClosed {x | ∃ y, b ≤ dist (φ x) (φ y) ∧ TubePath f t L x y} := by
  let s := {p : X × X | b ≤ dist (φ p.1) (φ p.2) ∧ TubePath f t L p.1 p.2}
  have hs : IsClosed s := (isClosed_le continuous_const
    ((hφ.comp continuous_fst).dist (hφ.comp continuous_snd))).inter (isClosed_TubePath hf t L)
  convert (hs.isCompact.image continuous_fst).isClosed using 1
  ext x
  simp [s]

end InvariantGraphs
