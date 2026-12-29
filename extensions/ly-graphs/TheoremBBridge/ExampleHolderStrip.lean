import TheoremBBridge.ExampleHolderBox

/-!
# Packing a scalar Hölder graph over the torus

Disjoint balls centered on a scalar graph in the product of the torus
and the real line fit inside a strip. The strip's vertical sections have
length bounded by the Hölder modulus, whereas each ball has cubic volume.
A separated family of maximal cardinality gives the matching cover.
-/

open Real Set Filter Metric MeasureTheory
open scoped ENNReal
open InvariantGraphs.ExampleCat

namespace InvariantGraphs.ExampleCat
noncomputable section

variable {p B r : ℝ} {u : X → ℝ}

private theorem strip_volume (hB : 0 ≤ B) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : ∀ x y, |u x - u y| ≤ B * dist x y ^ p) (hr : 0 < r) (hr' : r ≤ 1)
    (S : Finset X) :
    (haar.prod volume) (⋃ x ∈ S, closedBall (x,u x) r) ≤
      ENNReal.ofReal (2 * ((1+B) * r ^ p)) := by
  have hm : MeasurableSet (⋃ x ∈ S, closedBall (x,u x) r) :=
    MeasurableSet.biUnion S.countable_toSet fun _ _ => measurableSet_closedBall
  rw [Measure.prod_apply hm]
  refine le_trans (b := ∫⁻ _ : X, ENNReal.ofReal (2 * ((1+B) * r ^ p)) ∂haar)
    (lintegral_mono fun x => ?_) (by simp)
  refine le_trans (b := volume (closedBall (u x) ((1+B) * r ^ p)))
    (measure_mono ?_) (Real.volume_closedBall _ _).le
  intro y hy
  obtain ⟨z,_,hd⟩ := mem_iUnion₂.mp (mem_preimage.mp hy)
  have hxy : dist x z ≤ r ∧ dist y (u z) ≤ r := max_le_iff.mp (mem_closedBall.mp hd)
  have hdiff : dist (u z) (u x) ≤ B * r ^ p := by
    rw [dist_comm,Real.dist_eq]
    exact (hu x z).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow dist_nonneg hxy.1 hp) hB)
  have hs : r ≤ r ^ p := by simpa using rpow_le_rpow_of_exponent_ge hr hr' hp'
  rw [mem_closedBall,add_mul,one_mul]
  exact (dist_triangle _ (u z) _).trans (add_le_add (hxy.2.trans hs) hdiff)

/-- The constant is uniform in the finite separated set. -/
theorem scalar_packing (hB : 0 ≤ B) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : ∀ x y, |u x - u y| ≤ B * dist x y ^ p) (hr : 0 < r) (hr' : 2*r ≤ 1)
    (S : Finset X)
    (hs : (S : Set X).Pairwise (fun x y => 2*r < dist (x,u x) (y,u y))) :
    (S.card : ℝ) * r ^ 3 ≤ ((1+B)/4) * r ^ p := by
  let V (x : X) := closedBall (x,u x) r
  have hd : (S : Set X).PairwiseDisjoint V := by
    intro x hx y hy hxy
    exact closedBall_disjoint_closedBall (by rw [← two_mul]; exact hs hx hy hxy)
  have hv (x : X) : (haar.prod volume) (V x) =
      ENNReal.ofReal (2*r) * ENNReal.ofReal (2*r) * ENNReal.ofReal (2*r) := by
    rw [show V x = _ from (closedBall_prod_same x (u x) r).symm,Measure.prod_prod,
      haar_closedBall,Real.volume_closedBall,min_eq_right hr']
  have hh := strip_volume hB hp hp' hu hr (by linarith) S
  rw [measure_biUnion_finset hd (fun _ _ => measurableSet_closedBall)] at hh
  simp only [hv,Finset.sum_const,nsmul_eq_mul] at hh
  have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*r),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*((1+B)*r^p))] at hl
  linarith only [hl]

private theorem finite_net {Y : Type} [MetricSpace Y] {f : X → Y} {C : ℝ} (hr : 0 < r)
    (h : ∀ S : Finset X, (S : Set X).Pairwise (fun x y => r < dist (f x) (f y)) →
      (S.card : ℝ) ≤ C) :
    ∃ S : Finset X, (S.card : ℝ) ≤ C ∧ ∀ x : X, ∃ y ∈ S, dist (f x) (f y) ≤ r := by
  classical
  let A := {n : ℕ | ∃ S : Finset X, S.card = n ∧
    (S : Set X).Pairwise (fun x y => r < dist (f x) (f y))}
  have hn : A.Nonempty := ⟨0,∅,rfl,by simp⟩
  have hb : BddAbove A := by
    obtain ⟨N,hN⟩ := exists_nat_ge C
    refine ⟨N,?_⟩
    rintro _ ⟨S,rfl,hs⟩
    exact Nat.cast_le.mp ((h S hs).trans hN)
  obtain ⟨S,hS,hs⟩ := Nat.sSup_mem hn hb
  refine ⟨S,h S hs,fun x => ?_⟩
  by_contra! hx
  have hx' : x ∉ S := fun hmem => (hx x hmem).not_ge (by simpa using hr.le)
  have hnext : S.card + 1 ∈ A := by
    refine ⟨insert x S,Finset.card_insert_of_notMem hx',?_⟩
    rw [Finset.coe_insert]
    exact hs.insert fun y hy _ => ⟨hx y hy,by rw [dist_comm]; exact hx y hy⟩
  exact (Nat.lt_succ_self _).not_ge ((le_csSup hb hnext).trans_eq hS.symm)

/-- A cover by closed balls centered on the scalar graph. -/
theorem scalar_cover (hB : 0 ≤ B) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : ∀ x y, |u x - u y| ≤ B * dist x y ^ p) (hr : 0 < r) (hr' : 2*r ≤ 1) :
    ∃ S : Finset X, (S.card : ℝ) * r ^ 3 ≤ ((1+B)/4) * r ^ p ∧
      ∀ x : X, ∃ y ∈ S, dist (x,u x) (y,u y) ≤ 2*r := by
  have hpos : 0 < r ^ 3 := by positivity
  obtain ⟨S,hS,hcov⟩ := finite_net (f := fun x => (x,u x)) (by positivity : 0 < 2*r)
    (fun S hs => (le_div_iff₀ hpos).mpr (scalar_packing hB hp hp' hu hr hr' S hs))
  exact ⟨S,(le_div_iff₀ hpos).mp hS,hcov⟩

end
end InvariantGraphs.ExampleCat
