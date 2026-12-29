import PesinBridge.TerminalOrbit
import PesinBridge.Tube

/-!
# Finite orbit windows and the terminal distance

These comparisons only concern the indicated finite interval. In
particular an anchor chosen by closure can depend on its depth.
-/

open Set Topology Filter

namespace SmoothDynamics.Pesin

variable {X : Type} [MetricSpace X] {f : X ≃ X} {t R L : ℝ} {n : ℕ} {x y z : X}

/-- An exponential distance bound up to backward time n. -/
def OrbitWindow (f : X ≃ X) (t R : ℝ) (n : ℕ) (x y : X) : Prop :=
  ∀ i ≤ n, dist (f.symm^[i] x) (f.symm^[i] y) ≤ R * Real.exp (-t * i)

namespace OrbitWindow

theorem symm (hxy : OrbitWindow f t R n x y) : OrbitWindow f t R n y x := by
  intro i hi
  rw [dist_comm]
  exact hxy i hi

theorem mono (hxy : OrbitWindow f t R n x y) (h : R ≤ L) : OrbitWindow f t L n x y :=
  fun i hi => (hxy i hi).trans (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)

theorem trans (hxy : OrbitWindow f t R n x y) (hyz : OrbitWindow f t L n y z) :
    OrbitWindow f t (R + L) n x z := by
  intro i hi
  rw [add_mul]
  exact (dist_triangle _ _ _).trans (add_le_add (hxy i hi) (hyz i hi))

theorem refl (f : X ≃ X) (t : ℝ) (n : ℕ) (x : X) (h : 0 ≤ R) :
    OrbitWindow f t R n x x := by
  intro i _
  rw [dist_self]
  exact mul_nonneg h (Real.exp_pos _).le

theorem of_tube {s : ℝ} (hy : y ∈ InvariantGraphs.Tube f s R x)
    (h : t ≤ s) (hR : 0 ≤ R) (n : ℕ) : OrbitWindow f t R n x y :=
  fun i _ => (hy i).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg i))) hR)

theorem iff_terminal : OrbitWindow f t R n x y ↔
    terminalDist (fun i => f.symm^[i]) t n x y ≤ R * Real.exp (-t * n) := by
  have hm (i : ℕ) : Real.exp (t * ((n : ℝ) - i)) * (R * Real.exp (-t * n)) =
      R * Real.exp (-t * i) := by
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  simp only [OrbitWindow, terminalDist_le_iff, hm]

/-- Approximate a closure point by a genuine anchor with any prescribed
finite orbit accuracy. -/
theorem of_closure {G : Set X} (hi : Continuous f.symm) (hx : x ∈ closure G)
    (hR : 0 < R) (t : ℝ) (n : ℕ) : ∃ y ∈ G, OrbitWindow f t R n x y := by
  let P := fun i : ℕ => f.symm^[i]
  have hd : Continuous (Function.uncurry (terminalDist P t n)) := by
    have h := continuousOn_terminalDist (P := P) (n := n) (C := univ)
      (fun i _ => (hi.iterate i).continuousOn) t
    rwa [univ_prod_univ, continuousOn_univ] at h
  have hc : Continuous (terminalDist P t n x) :=
    hd.comp (continuous_const.prodMk continuous_id)
  have h₀ : terminalDist P t n x x < R * Real.exp (-t * n) := by
    rw [terminalDist_self]
    exact mul_pos hR (Real.exp_pos _)
  have hu := (hc.tendsto x).eventually_lt_const h₀
  obtain ⟨y, hy, hyg⟩ := mem_closure_iff_nhds.mp hx _ hu
  exact ⟨y, hyg, iff_terminal.mpr (le_of_lt hy)⟩

end OrbitWindow
end SmoothDynamics.Pesin
