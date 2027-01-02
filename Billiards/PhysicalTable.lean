module

public import Billiards.Level
public import Billiards.RestartFlowInstalled
public import Billiards.EntropyPlane
public import Billiards.OpticsComplexRow
public import Billiards.Consequences

/-!
# Physical realization in the Euclidean plane

Here the dynamics is the free-flight and specular-reflection motion of
the constructed body. An arbitrary return map is no longer an input.
-/

@[expose] public section
noncomputable section
namespace Billiards
open Coding Optics Entropy Restart Rounding
open scoped InnerProductSpace Topology

theorem planar_of_full {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Frame E} (full : Full f) : CRow.Planar f := by
  intro u
  have h : ⟪⟪u,f.H⟫_ℝ • f.H + ⟪u,f.V⟫_ℝ • f.V,u⟫_ℝ = ‖u‖^2 := by
    rw [← full u,real_inner_self_eq_norm_sq]
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_comm u f.H,
    real_inner_comm u f.V] at h
  simpa only [pow_two] using h

variable {A Q : Type} {blank : A} {δ : ℝ}

def physical (O : Oval Plane) : Motion := Flow.billiard O standardFrame

structure PhysicalTable (P : Parameters A Q blank δ) (T : Table Q A) where
  O : Oval Plane
  chain : BeamChain T δ blank standardFrame
  data : chain.P = P
  regular : RegularOval O
  installed : Installed chain.sides O
  routing : chain.Routing
  depth_pos : 1 ≤ chain.M

namespace PhysicalTable
variable {P : Parameters A Q blank δ} {T : Table Q A} (D : PhysicalTable P T)

def returns : BeamReturn (P.beams T) (Set.Ioo (-δ) δ) (physical D.O) := by
  rw [show P.beams T = D.chain.beams from congrArg (fun a : Parameters A Q blank δ ↦ a.beams T) D.data.symm]
  exact D.chain.beamReturn D.installed D.installed.height_bound D.routing

theorem flight (c : Config Q A) (t : ℝ) (ht : 0 ≤ t) :
    let y := height P.alphabet P.label P.scale c
    let z := Flow.embed standardFrame (physical D.O t (launch y))
    Flow.At D.O (Flow.aim standardFrame y) t z ∧ z.1 ∈ D.O.body ∧ ‖z.2‖ = 1 := by
  have he : height P.alphabet P.label P.scale c = D.chain.heightAt c :=
    congrArg (fun a : Parameters A Q blank δ ↦ height a.alphabet a.label a.scale c) D.data.symm
  rw [he]
  exact D.chain.coded_history D.installed D.installed.height_bound D.routing c t ht

theorem first (c : Config Q A) :
    physical D.O (D.returns.time (address c)) (encode P.alphabet P.label P.scale c) =
      encode P.alphabet P.label P.scale (T.step c) ∧
    ∀ t : ℝ, 0 < t → t < D.returns.time (address c) →
      physical D.O t (encode P.alphabet P.label P.scale c) ∉ crossingSet (Set.Ioo (-δ) δ) :=
  D.returns.first_return c

theorem quadratic (c : Config Q A) :
    (c.head.natAbs + 1)^2 ≤ D.chain.length c ∧
    D.chain.length c ≤ costFactor P.a P.b D.chain.M * (c.head.natAbs + 1)^2 := by
  have hh := D.chain.length_bound c
  rw [D.data] at hh
  exact hh

theorem located (q : Q) :
    IsCompact (closure (window (P.slotFor q))) ∧ ∀ p ∈ closure (window (P.slotFor q)),
      standardFrame.coord p.1 p.2 ∈ interior D.O.body :=
  D.installed.window_inside _ (P.state_fits q)

end PhysicalTable

end Billiards
