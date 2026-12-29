import TheoremBBridge.VerticalAction

/-!
# Projective exponents from pairs of actual tangent vectors

At a regular graph point the induced vertical exponent is the difference
of the two pure exponents. No slope basis along the orbit is required.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

variable {d k : ℕ} {N M : Type}
    [MetricSpace N] [ChartedSpace E(d) N]
    [MetricSpace M] [ChartedSpace E(k) M]
    {F : N ≃ N} {f : M ≃ M} {proj : N → M} {J : ∀ x : M, TangentSpace I(k) x → N}

variable [RiemannianBundle TX(k,M)] [RiemannianBundle TX(d,N)]
    {x : M} {v w : TangentSpace I(k) x} {a c : ℝ}

theorem rate_smul (h : HasRate (tangentNorm k f x v) c) {r : ℝ} (hr : r ≠ 0) :
    HasRate (tangentNorm k f x (r • v)) c := by
  have he : tangentNorm k f x (r • v) = fun n => ‖r‖ * tangentNorm k f x v n := by
    ext n
    rw [tangentNorm, map_smul, norm_smul, tangentNorm]
  rw [he]
  simpa only [zero_add] using (hasRate_const (norm_pos_iff.mpr hr)).mul h

theorem nonparallel (hv : HasRate (tangentNorm k f x v) c)
    (hw : HasRate (tangentNorm k f x w) a) (hne : w ≠ 0)
    (hac : a ≠ c) (t : ℝ) : w ≠ t • v := by
  rintro rfl
  have ht : t ≠ 0 := fun h => hne (by rw [h, zero_smul])
  exact hac (tendsto_nhds_unique hw.2 (rate_smul hv ht).2)

/-- Uniform bounds on unit vectors are required only at times tending to infinity. -/
def BoundedReturns (d k : ℕ) {N M : Type} [MetricSpace N] [ChartedSpace E(d) N]
    [RiemannianBundle TX(d,N)] [MetricSpace M] [ChartedSpace E(k) M]
    [RiemannianBundle TX(k,M)] (J : ∀ y : M, TangentSpace I(k) y → N) (f : M → M)
    (x : M) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ᶠ n in atTop,
    ∀ u, ‖u‖ = 1 → ‖rayDerivative d (J (f^[n] x)) u‖ ≤ C

theorem RayProjection.rate_le (P : RayProjection d k proj J) (h : RayAction k F f J)
    (hf : ContMDiff I(k) I(k) 1 f) (hi : ContMDiff I(k) I(k) 1 f.symm)
    (hF : ContMDiff I(d) I(d) 1 F) (hr : BoundedReturns d k J f x)
    (hv : v ≠ 0) (hc : HasRate (tangentNorm k f x v) c)
    (ha : HasRate (tangentNorm k f x w) a) {r : ℝ}
    (hu : HasRate (tangentNorm d F (J x v) (rayDerivative d (J x) v w)) r) :
    r ≤ a - c := by
  obtain ⟨C, hC, ht⟩ := hr
  exact le_of_returns hu (ha.div hc) hC
    (ht.mono fun n hn => P.iterate_le h hf hi hF hv w n hn)

theorem RayProjection.vertical_rate (P : RayProjection d k proj J) (h : RayAction k F f J)
    (hf : ContMDiff I(k) I(k) 1 f) (hi : ContMDiff I(k) I(k) 1 f.symm)
    (hF : ContMDiff I(d) I(d) 1 F) (hFi : ContMDiff I(d) I(d) 1 F.symm)
    (hp : ContMDiff I(d) I(k) 1 proj)
    (hr : BoundedReturns d k J f x) (hri : BoundedReturns d k J f.symm x)
    (he : Extremal d F (J x v)) (hv : v ≠ 0) (hw : w ≠ 0)
    (hc : HasRate (tangentNorm k f x v) c) (hci : HasRate (tangentNorm k f.symm x v) (-c))
    (ha : HasRate (tangentNorm k f x w) a) (hai : HasRate (tangentNorm k f.symm x w) (-a))
    (hac : a ≠ c) : a-c ∈ verticalRates d k F proj (J x v) := by
  have hn : rayDerivative d (J x) v w ≠ 0 := by
    intro hz
    obtain ⟨t, ht⟩ := P.kernel x _ hv w hz
    exact nonparallel hc ha hw hac t ht
  obtain ⟨r, s, hu, hui, htest⟩ := he _ hn
  refine ⟨_, P.vertical hp hv w, hn, htest _ (P.rate_le h hf hi hF hr hv hc ha hu) ?_⟩
  rw [neg_sub, ← neg_sub_neg]
  exact P.rate_le (h.symm hf hi) hi hf hFi hri hv hci hai hui

variable [MeasurableSpace M] {μ : Measure M} [IsFiniteMeasure μ]

theorem ae_boundedReturns {g : M → M} (hg : MeasurePreserving g μ μ)
    {K : M → ℝ} (hK : Measurable K)
    (hb : ∀ᵐ y ∂μ, ∀ u, ‖u‖ = 1 → ‖rayDerivative d (J y) u‖ ≤ K y) :
    ∀ᵐ y ∂μ, BoundedReturns d k J g y := by
  have ht (n : ℕ) := (hg.iterate n).quasiMeasurePreserving.ae hb
  filter_upwards [recurrent_bound hg hK, ae_all_iff.mpr ht] with y hy ht'
  obtain ⟨C, hC, h⟩ := hy
  exact ⟨C, hC, h.mono fun n hn u hu => (ht' n u hu).trans hn⟩

/-- Alternatively, a local bound near almost every base point suffices. -/
theorem ae_boundedReturns_of_local [SecondCountableTopology M] [BorelSpace M]
    {g : M → M} (hg : MeasurePreserving g μ μ)
    (hb : ∀ᵐ x ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      ∀ u, ‖u‖ = 1 → ‖rayDerivative d (J y) u‖ ≤ C) :
    ∀ᵐ y ∂μ, BoundedReturns d k J g y := by
  filter_upwards [hg.conservative.ae_frequently_mem_of_mem_nhds, hb] with x hx h
  obtain ⟨C, hC, ht⟩ := h
  exact ⟨C, hC, hx _ ht⟩

end
end LedrappierYoung.Vertical
