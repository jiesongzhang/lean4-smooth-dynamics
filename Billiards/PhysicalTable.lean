module

public import Billiards.Table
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
  rw [← D.data]
  exact D.chain.beamReturn D.installed D.installed.height_bound D.routing

theorem flight (c : Config Q A) (t : ℝ) (ht : 0 ≤ t) :
    let y := height P.alphabet P.label P.scale c
    let z := Flow.embed standardFrame (physical D.O t (launch y))
    Flow.At D.O (Flow.aim standardFrame y) t z ∧ z.1 ∈ D.O.body ∧ ‖z.2‖ = 1 := by
  rw [← D.data]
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

/-- A common dyadic section for arbitrary choices of the finite machine
and the branch encoding, assuming a supply of the local optical solutions. -/
theorem tables_of_supply {ρ : ℝ} (hr : 0 < ρ) (hs : |ρ| ≤ 1/1024)
    (H : Supply standardFrame ρ) :
    ∃ a : ℕ, ∀ {A Q : Type} {blank : A}
      (P : Parameters A Q blank ((2:ℝ)^a)⁻¹) (T : Table Q A),
      Nonempty (PhysicalTable P T) := by
  obtain ⟨τ,hτ,h⟩ := all_rules standardFrame_full hr hs H
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
  obtain ⟨a,ha⟩ := (ht.eventually (gt_mem_nhds hτ)).exists
  have hd : ((2:ℝ)^a)⁻¹ ≤ τ := by
    change (2:ℝ)⁻¹ ^ a < τ at ha
    rw [inv_pow] at ha
    exact ha.le
  refine ⟨a,?_⟩
  intro A Q blank P T
  obtain ⟨O,S,he,_,hm,ho,hi,hR⟩ := h _ (by positivity) hd P T
  exact ⟨⟨O,S,he,ho,hi,hR,hm⟩⟩

end Billiards
