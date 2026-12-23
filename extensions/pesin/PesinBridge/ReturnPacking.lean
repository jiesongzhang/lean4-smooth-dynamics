import PesinBridge.RealPacket

/-!
# Packing return windows using one ambient coordinate map

Intersecting label neighborhoods give two orbit windows through one
common point. The slow cone in the first chart controls their terminal
distance. Uniform packing follows in the common Euclidean coordinates
of the returning points.
-/

open Set Metric Filter MeasureTheory SmoothDynamics.Pesin
open scoped NNReal
open RenormalisationCLT.Pesin.Maldonado

namespace InvariantGraphs.FastBox

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {f : X ≃ X}
    {k du : ℕ} {τ a l K δ β t s R B G H : ℝ}
    (b : FastBox μ f τ k du)

/-- At a common reference level, an overlap of labels is an overlap of
actual points. -/
theorem window_of_neighbor_inter {w : Eu du} {n : ℕ} {x y : X} {L : ℝ}
    (h : (b.neighborLabels w t L n x ∩ b.neighborLabels w t L n y).Nonempty) :
    OrbitWindow f t (2 * L) n x y := by
  obtain ⟨_, ⟨p, ⟨hp, hπp, hxp⟩, rfl⟩, ⟨q, ⟨hq, hπq, hyq⟩, hρ⟩⟩ := h
  have he : q = p := b.coord_inj hq hp (hπq.trans hπp.symm) hρ
  subst q
  rw [two_mul]
  exact hxp.trans hyq.symm

/-- A single adapted chart at the first center suffices for the comparison.
The second center only needs to lie on the same level and in the window. -/
theorem terminal_le_of_return_chart {n : ℕ} {x y : X}
    (hl : Real.exp l + δ ≤ Real.exp t) (ha : Real.exp t ≤ Real.exp a - δ)
    (hB : 0 ≤ B) (hπ : b.π x = b.π y) (hxy : OrbitWindow f t R n x y)
    (A : ReturnChart f b.D (fun y => (b.π y, b.ρ y)) a l K δ β t s R B n x) :
    terminalDist (fun i => f.symm^[i]) t n x y ≤
      B * (B * dist (f.symm^[n] x) (f.symm^[n] y)) := by
  have hr : 0 ≤ R := by simpa using dist_nonneg.trans (hxy 0 (Nat.zero_le n))
  have he : (A.A (A.p x) + A.v).1 = (A.A (A.p y) + A.v).1 := by
    rw [A.read x (OrbitWindow.refl f t n x hr), A.read y hxy]
    exact hπ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (A.terminal y hxy) hB)
  apply A.S.terminalDist_le hl ha A.near he hB (ε := 0) (by simp)
  simpa only [zero_mul, Real.exp_zero, mul_one] using A.upper y hxy

/-- A common pair of chart constants controls all compact tests, return
times and levels. -/
theorem returnPacking_of_charts {w : Eu du} (hi : Continuous f.symm)
    (hw : w ∈ b.B) (ht : t ≤ s) (hB : 1 ≤ B) (hG : 0 < G)
    (hR : 2 * ((2 + B) * G) ≤ R) (hH : 0 < H) (hsmall : B * H ≤ G)
    (hpl : ∀ y ∈ b.A, b.q (y,w) ∈ Tube f s H y)
    (hl : Real.exp l + δ ≤ Real.exp t) (ha : Real.exp t ≤ Real.exp a - δ)
    (c : X → Eu k) {P Q : ℝ≥0} (hp : LipschitzOnWith P c b.D)
    (hq : ∀ x ∈ b.D, ∀ y ∈ b.D, dist x y ≤ Q * dist (c x) (c y))
    (hchart : ∀ x ∈ b.A, ∀ n : ℕ, f.symm^[n] x ∈ b.A →
      Nonempty (ReturnChart f b.D (fun y => (b.π y, b.ρ y)) a l K δ β t s R B n x)) :
    b.ReturnPacking w a l K δ β t G := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  let L := B * B * Q + P * (2 * (2 + B)) + 1
  have hL : 0 < L := by unfold L; positivity
  have h₁ : B * B * Q ≤ L := by
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right one_pos.le)
  have h₂ : P * (2 * (2 + B)) ≤ L := by
    exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right one_pos.le)
  apply b.returnPacking_of_terminal hi
  intro C hC _ _
  refine ae_of_all _ fun u => ⟨L, hL, Eventually.of_forall fun n => ?_⟩
  let z (x : X) := c (f.symm^[n] x)
  refine ⟨terminalDist (fun i => f.symm^[i]) t n, G * Real.exp (-t * n),
    b.neighborLabels w t ((2 + B) * G) n, z, by positivity,
    continuousOn_terminalDist (fun i _ => (hi.iterate i).continuousOn) t,
    fun x _ => terminalDist_self x, fun x _ y _ => terminalDist_comm x y, ?_, ?_⟩
  · intro x hx
    obtain ⟨A⟩ := hchart x (hC hx.1.1) n (hC hx.1.2)
    exact b.packet_of_chart hw hC ht hB hG hR hH hsmall hpl A
  · intro x hx y hy hh
    have hx' : f.symm^[n] x ∈ b.D := b.sub (hC hx.1.2)
    have hy' : f.symm^[n] y ∈ b.D := b.sub (hC hy.1.2)
    obtain ⟨A⟩ := hchart x (hC hx.1.1) n (hC hx.1.2)
    have hxy := b.window_of_neighbor_inter hh
    have hπ : b.π x = b.π y :=
      (show b.π x = u from hx.2).trans (show b.π y = u from hy.2).symm
    constructor
    · refine (b.terminal_le_of_return_chart hl ha hB₀.le hπ (hxy.mono hR) A).trans ?_
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hq _ hx' _ hy') hB₀.le) hB₀.le).trans ?_
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₁ dist_nonneg
    · refine (hp.dist_le_mul _ hx' _ hy').trans
        ((mul_le_mul_of_nonneg_left (hxy n le_rfl) P.coe_nonneg).trans ?_)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (by positivity))
      exact le_of_eq (by ring)

end InvariantGraphs.FastBox
