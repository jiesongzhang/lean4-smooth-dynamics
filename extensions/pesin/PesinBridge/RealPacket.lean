import PesinBridge.ReturnChart

open Set Metric Filter MeasureTheory SmoothDynamics.Pesin
open RenormalisationCLT.Pesin.Maldonado

namespace InvariantGraphs.FastBox

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {f : X ≃ X}
    {k du : ℕ} {τ a l K δ β t s R B G H : ℝ}
    (b : FastBox μ f τ k du)

/-- Read the transverse labels of real points in the enlarged orbit neighborhood. -/
def neighborLabels (w : Eu du) (t L : ℝ) (n : ℕ) (x : X) : Set (Eu (k-du)) :=
  b.ρ '' {z | z ∈ b.D ∧ b.π z = w ∧ OrbitWindow f t L n x z}

theorem packet_of_chart {w u : Eu du} {C : Set X} {n : ℕ} {x : X}
    (hw : w ∈ b.B) (hC : C ⊆ b.A) (ht : t ≤ s) (hB : 1 ≤ B)
    (hG : 0 < G) (hR : 2 * ((2 + B) * G) ≤ R)
    (hH : 0 < H) (hsmall : B * H ≤ G)
    (hpl : ∀ y ∈ b.A, b.q (y,w) ∈ Tube f s H y)
    (A : ReturnChart f b.D (fun y => (b.π y, b.ρ y)) a l K δ β t s R B n x) :
    SupportedPacket du (k-du) a l K δ β t G n
      (b.label w '' (C ∩ b.π ⁻¹' {u}))
      (b.ρ '' ((C ∩ f.symm^[n] ⁻¹' C ∩ b.π ⁻¹' {u}) ∩
        {y | terminalDist (fun i => f.symm^[i]) t n x y ≤ G * Real.exp (-t * n)}))
      (b.neighborLabels w t ((2 + B) * G) n x) := by
  have hHG : H ≤ G := (le_mul_of_one_le_left hH.le hB).trans hsmall
  have h₁ : 2 * G ≤ R := by nlinarith
  have h₂ : G ≤ R := by linarith
  let E := ((C ∩ f.symm^[n] ⁻¹' C ∩ b.π ⁻¹' {u}) ∩
    {y | terminalDist (fun i => f.symm^[i]) t n x y ≤ G * Real.exp (-t * n)})
  have pair (y : X) (hy : y ∈ E) :
      (A.A (A.p (b.q (y,w))) + A.v).1 = w ∧ (A.A (A.p y) + A.v).1 = u := by
    have hyA := hC hy.1.1.1
    have hxy : OrbitWindow f t G n x y := OrbitWindow.iff_terminal.mpr hy.2
    have hxq := hxy.trans (OrbitWindow.of_tube (hpl y hyA) ht hH.le n)
    rw [A.read _ (hxq.mono (by linarith)), A.read _ (hxy.mono h₂)]
    exact ⟨(b.maps y hyA w hw).2, hy.1.2⟩
  by_cases hh : E.Nonempty
  · obtain ⟨o, ho⟩ := hh
    refine ⟨A.S, A.A, A.v, A.p (b.q (o,w)), A.p o, A.beta, A.near, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    change y ∈ E at hy
    have hyA := hC hy.1.1.1
    have hxy : OrbitWindow f t G n x y := OrbitWindow.iff_terminal.mpr hy.2
    have hxq := hxy.trans (OrbitWindow.of_tube (hpl y hyA) ht hH.le n)
    have hxq' := hxq.mono (show G + H ≤ R by linarith)
    refine ⟨A.p (b.q (y,w)), A.p y, (pair _ hy).1.trans (pair _ ho).1.symm,
      (pair _ hy).2.trans (pair _ ho).2.symm, ?_, ?_, ?_, ?_⟩
    · rw [A.read _ hxq']
      exact mem_image_of_mem (b.label w) ⟨hy.1.1.1, hy.1.2⟩
    · rw [A.read _ (hxy.mono h₂)]
    · intro i hi
      exact (A.track _ _ (hxy.mono h₂) hxq' H hH.le (hpl y hyA) i hi).trans
        (mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le)
    · intro p hp htrack
      obtain ⟨z, hz, he, hd⟩ := A.realize _ hxq' G ⟨hG.le, h₂⟩ p htrack
      rw [he]
      refine ⟨z, ⟨hz, ?_, (hxq.trans hd).mono (by linarith)⟩, rfl⟩
      rw [he] at hp
      exact hp.trans (pair _ ho).1
  · refine ⟨A.S, A.A, A.v, 0, 0, A.beta, A.near, ?_⟩
    rintro _ ⟨y, hy, _⟩
    exact (hh ⟨y, hy⟩).elim

end InvariantGraphs.FastBox
