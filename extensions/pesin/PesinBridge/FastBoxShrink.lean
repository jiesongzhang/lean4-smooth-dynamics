import PesinBridge.BoxCoordinates

/-!
# Restriction to arbitrarily small past tubes at a lower threshold

A finite initial segment is controlled by joint continuity at a center.
The original tube exponent handles the entire tail. This gives a smaller
box at the original threshold, keeping the same plaque coordinates.
-/

open Set Filter MeasureTheory Metric Topology

namespace InvariantGraphs.FastBox

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {f : X ≃ X} {t s R : ℝ} {k du : ℕ} (b : FastBox μ f t k du)

/-- Near each marked center the plaque map takes values in arbitrarily
small tubes at every strictly smaller exponent. -/
theorem eventually_tube (hi : Continuous f.symm) (hs : s < t) (hR : 0 < R)
    {x : X} (hx : x ∈ b.A) :
    ∀ᶠ p in 𝓝[b.A ×ˢ b.B] (x, b.π x), b.q p ∈ Tube f s R p.1 := by
  have hw : Tendsto (fun n : ℕ => Real.exp (-(t - s) * n)) atTop (𝓝 0) :=
    (Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos (sub_pos.mpr hs))
      (fun _ => le_rfl)).tendsto_atTop_zero
  have hsmall : ∀ᶠ n : ℕ in atTop, b.R * Real.exp (-(t - s) * n) < R :=
    (hw.const_mul b.R).eventually_lt_const (by simpa using hR)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  have hq := (b.cont (x, b.π x) ⟨hx, interior_subset (b.window x hx)⟩).tendsto
  rw [b.center x hx] at hq
  have hnear : ∀ᶠ p in 𝓝[b.A ×ˢ b.B] (x, b.π x), ∀ n ∈ Iio N,
      dist (f.symm^[n] p.1) (f.symm^[n] (b.q p)) < R * Real.exp (-s * n) := by
    refine (eventually_all_finite (finite_Iio N)).mpr fun n _ => ?_
    have hf : Tendsto Prod.fst (𝓝[b.A ×ˢ b.B] (x, b.π x)) (𝓝 x) :=
      continuous_fst.continuousWithinAt.tendsto
    have hd := (hi.iterate n).tendsto x
    exact ((hd.comp hf).dist (hd.comp hq)).eventually_lt_const
      (by rw [dist_self]; positivity)
  filter_upwards [hnear, self_mem_nhdsWithin] with p h hp n
  rcases lt_or_ge n N with hn | hn
  · exact (h n hn).le
  refine ((b.maps p.1 hp.1 p.2 hp.2).1.2 n).trans ?_
  rw [show -t * (n : ℝ) = -(t - s) * n + -s * n by ring, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hN n hn).le (Real.exp_pos _).le

variable [BorelSpace X] [CompactSpace X]

/-- A prescribed positive compact set of centers contains a positive
subblock with a common window and with every plaque in a smaller tube.
The chart, threshold and parametrization are unchanged. -/
theorem shrink (hi : Continuous f.symm) {V : Set X} (hV : V ⊆ b.A)
    (hc : IsCompact V) (hp : 0 < μ V) (hs : s < t) (hR : 0 < R) :
    ∃ c : FastBox μ f t k du, c.A ⊆ V ∧ c.B ⊆ b.B ∧ c.D = b.D ∧ c.π = b.π ∧
      c.ρ = b.ρ ∧ c.q = b.q ∧ c.R = b.R ∧
      ∀ x ∈ c.A, ∀ u ∈ c.B, c.q (x, u) ∈ Tube f s R x := by
  have hpos : 0 < (μ.restrict V) V := by
    rwa [Measure.restrict_apply hc.measurableSet, inter_self]
  have hw : 0 < (μ.restrict V) (V ∩ (μ.restrict V).support) := by
    rw [← compl_compl (μ.restrict V).support, ← sdiff_eq, measure_sdiff_null
      Measure.measure_compl_support]
    exact hpos
  obtain ⟨x, hxV, hx⟩ := nonempty_of_measure_ne_zero hw.ne'
  have hxA := hV hxV
  obtain ⟨U, hU, W, hW, hq⟩ := mem_nhdsWithin_prod_iff.mp
    (b.eventually_tube hi hs hR hxA)
  have hB : b.B ∈ 𝓝 (b.π x) := mem_interior_iff_mem_nhds.mp (b.window x hxA)
  rw [nhdsWithin_eq_nhds.mpr hB] at hW
  obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hW hB)
  let B := closedBall (b.π x) r
  have hπ : b.π ⁻¹' interior B ∈ 𝓝[b.A] x :=
    (b.cont_π x hxA).preimage_mem_nhdsWithin
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr)))
  obtain ⟨d, hd, hd'⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem hU hπ)
  let A := closedBall x (d / 2) ∩ V
  have hAc : IsCompact A := hc.inter_left isClosed_closedBall
  have hAp : 0 < μ A := by
    have hh := (Measure.mem_support_iff_forall x).mp hx _
      (closedBall_mem_nhds x (half_pos hd))
    rwa [Measure.restrict_apply' hc.measurableSet] at hh
  have hAV : A ⊆ V := inter_subset_right
  have hAA := hAV.trans hV
  have hBB : B ⊆ b.B := hr'.trans inter_subset_right
  have hcent (z : X) (hz : z ∈ A) : z ∈ U ∧ b.π z ∈ interior B :=
    hd' ⟨closedBall_subset_ball (half_lt_self hd) hz.1, hAA hz⟩
  let c : FastBox μ f t k du :=
    { b with A := A, B := B
             compactA := hAc
             compactB := isCompact_closedBall _ _
             sub := hAA.trans b.sub
             pos := hAp
             window := fun z hz => (hcent z hz).2
             cont := b.cont.mono (prod_mono hAA hBB)
             maps := fun z hz u hu => b.maps z (hAA hz) u (hBB hu)
             center := fun z hz => b.center z (hAA hz)
             coherent := fun z hz w hw u hu h v hv =>
               b.coherent z (hAA hz) w (hAA hw) u (hBB hu) h v (hBB hv)
             leaf := fun z hz u hu => b.leaf z (hAA hz) u (hBB hu) }
  refine ⟨c, hAV, hBB, rfl, rfl, rfl, rfl, rfl, fun z hz u hu => ?_⟩
  exact hq (show (z, u) ∈ U ×ˢ W from ⟨(hcent z hz).1, (hr' hu).1⟩)

end InvariantGraphs.FastBox
