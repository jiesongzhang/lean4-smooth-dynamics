import TheoremBBridge.BowenGeometry
import ErgodicTheory.Entropy.AbramovRokhlin

/-!
# Exact dimension from the two-sided orbit criterion

One regular observation produces generating labels for both T and its
inverse. We compute both conditional dimensions from the corresponding
stopped words, realize the one-level Lyapunov profiles, construct the
coding, and deduce the ambient local and both Hausdorff dimensions.
For factors with the same pair of rates even measurability suffices for
the dimension gain formula.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Entropy ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.Subordinate
open SmoothDynamics.LocalDimension SmoothDynamics.ConditionalPlaques
open SmoothDynamics.ConditionalTower LedrappierYoung
open scoped Topology ENNReal

namespace InvariantGraphs.Bowen

open ProductGeometry TwoSided PartitionBridge

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {S : Set X} {a b ε : ℝ} {p : Block X}

/-- Fine labels generate on a conull measurable subset, without needing
any measurability of the radii or of the testing set S. -/
theorem Bounds.separates (H : Bounds μ T S a b ε) (hp : Regular μ p ε) :
    ∃ D : Set X, MeasurableSet D ∧ (∀ᵐ x ∂μ, x ∈ D) ∧
      InjOn (fun x (n : ℕ) => past T p.read (T^[n] x)) D := by
  obtain ⟨B, hB, hm, h0⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (H.full.and H.diameter))
  have good (x : X) (hx : x ∈ Bᶜ) : x ∈ S ∧ Outer T S x a b ε :=
    by_contra fun h => hx (hB h)
  refine ⟨Bᶜ, hm.compl, ae_iff.mpr (by simpa using h0), ?_⟩
  intro x hx y hy he
  obtain ⟨u, v, hu, hv, N, hN⟩ := (good x hx).2
  have hz := (hu.tendsto_zero (neg_neg_of_pos H.pos)).max
    (hv.tendsto_zero (neg_neg_of_pos H.inv_pos))
  rw [max_self] at hz
  apply dist_le_zero.mp
  refine ge_of_tendsto hz ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (hN n hn n hn y (good y hy).1
    (fun i _ => hp.fine _ _ (congrFun (congrFun he i) 0))
    (fun i _ => hp.fine _ _ (congrFun (congrFun he 0) i))).le

/-- The simultaneous coding for the two canonical labels. -/
theorem Bounds.coding (H : Bounds μ T S a b ε) (ht : MeasurePreserving T μ μ)
    (hi : MeasurePreserving T.symm μ μ) (hp : Regular μ p ε) :
    Coding μ T (pastLabel T hi.measurable p.meas) (pastLabel T.symm ht.measurable p.meas) := by
  have hc := lt_min H.pos H.inv_pos
  obtain ⟨k, hk⟩ := horizon hc (min_le_left _ _)
  obtain ⟨l, hl⟩ := horizon hc (min_le_right _ _)
  refine ⟨p, fun n => centeredWord ht.measurable p.meas (k n),
    fun n => centeredWord hi.measurable p.meas (l n), S, _, hc, H.full,
    ae_of_all _ fun _ => ⟨1, zero_lt_one, fun _ _ _ => Iff.rfl⟩,
    ae_of_all _ fun _ => ⟨1, zero_lt_one, fun _ _ _ => Iff.rfl⟩, ?_, ?_,
    (H.words ht hi hp).mono fun _ h => h hk hl⟩
  · exact fun n _ _ h => funext fun i => h _ ((Nat.le_of_lt_succ i.isLt).trans (hk.le n))
  · exact fun n _ _ h => funext fun i => h _ ((Nat.le_of_lt_succ i.isLt).trans (hl.le n))

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]

theorem Bounds.entropy (H : Bounds μ T S a b ε) (ht : MeasurePreserving T μ μ)
    (hi : Measurable T.symm) (hp : Regular μ p ε) :
    (pastEntropy μ ht.measurable p.meas : EReal) = ksEntropy μ T ∧
      ObservationData μ T (pastLabel T hi p.meas) (ksEntropy μ T).toReal := by
  obtain ⟨D, hm, hfull, hinj⟩ := H.separates hp
  exact Terminal.terminal_observation ht hi p.meas
    (past_observation ht.measurable hi p.meas hm hfull hinj)

/-- Conditioning on the entire past fixes the backward half of the
rectangle. Thus a conditional word has the mass of the fitting joint
cell under this law, even though its two halves need not be independent. -/
theorem Bounds.conditional (H : Bounds μ T S a b ε) (ht : Ergodic T μ)
    (hi : Measurable T.symm) (hp : Regular μ p ε) :
    ∀ᵐ x ∂μ, HasLocalDimension (law μ (past T p.read) x) x ((ksEntropy μ T).toReal / a) := by
  have hi' : MeasurePreserving T.symm μ μ :=
    MeasurePreserving.symm ⟨T, ht.measurable, hi⟩ ht.toMeasurePreserving
  have hc := lt_min H.pos H.inv_pos
  obtain ⟨k, hk⟩ := horizon hc (min_le_left _ _)
  obtain ⟨l, hl⟩ := horizon hc (min_le_right _ _)
  let A := pastLabel T hi p.meas
  let U := centeredWord ht.measurable p.meas
  let V := centeredWord hi p.meas
  filter_upwards [H.words ht.toMeasurePreserving hi' hp, centeredWord_rates ht hi p.meas,
    ae_ae_condExpKernel A.le H.full, ae_same_label (μ := μ) A.meas] with x hfit hrate hs heq
  have := (A.disintegration μ).finite x
  apply (hfit hk hl).dimension hc hs
  have he (n : ℕ) : (A.law μ x).real ((U (k n)).cell x ∩ (V (l n)).cell x) =
      (U (k n)).mass (past T p.read) μ x := by
    apply measureReal_congr
    filter_upwards [heq] with y hy
    exact and_iff_left (show y ∈ (V (l n)).cell x from funext fun j => congrFun hy j.val)
  have hr := rate_subseq hrate.1 hk.diverges hk.ratio
  rw [← (H.entropy ht.toMeasurePreserving hi hp).1, EReal.toReal_coe]
  change HasRate (fun n => (A.law μ x).real ((U (k n)).cell x ∩ (V (l n)).cell x)) _
  simp_rw [he]
  convert hr using 1
  ring

/-- An actual one-level profile with KS endpoint and dimension supplied
by the orbit estimates. -/
noncomputable def Bounds.profile (H : Bounds μ T S a b ε) (ht : Ergodic T μ)
    (hi : Measurable T.symm) (hp : Regular μ p ε) :
    FactorProfile μ T 1 (fun _ => a) where
  label := fun _ => pastLabel T hi p.meas
  h := fun i => if i = 0 then 0 else (ksEntropy μ T).toReal
  δ := fun i => if i = 0 then 0 else (ksEntropy μ T).toReal / a
  h_zero := rfl
  δ_zero := rfl
  obs := by
    intro i hi₀ hi₁
    obtain rfl : i = 1 := le_antisymm hi₁ hi₀
    exact (H.entropy ht.toMeasurePreserving hi hp).2
  endpoint := by
    change ((ksEntropy μ T).toReal : EReal) = _
    rw [← (H.entropy ht.toMeasurePreserving hi hp).1, EReal.toReal_coe]
  ly := by
    intro i hi₀ hi₁
    obtain rfl : i = 1 := le_antisymm hi₁ hi₀
    simp [mul_div_cancel₀ _ H.pos.ne']
  dim := by
    intro i hi₀ hi₁
    obtain rfl : i = 1 := le_antisymm hi₁ hi₀
    exact H.conditional ht hi hp

variable [CompactSpace X] [BorelSpace X]

/-- In the one-rate-per-direction setting the entropy and all dimensions
are determined without assumptions on the conditional measures. -/
theorem Bounds.exact (H : Bounds μ T S a b ε) (ht : Ergodic T μ) :
    ∃ h : ℝ, (h : EReal) = ksEntropy μ T ∧
      InvariantGraphs.LedrappierYoung.Exact μ (h / a + h / b) := by
  obtain ⟨p, hp⟩ := exists_regular μ H.scale
  have hi := GeometricBound.inverse_measurable ht.measurable
  let e : X ≃ᵐ X := ⟨T, ht.measurable, hi⟩
  have hr : Ergodic T.symm μ := Ergodic.symm (e := e) ht
  have hs : ksEntropy μ T.symm = ksEntropy μ T :=
    ksEntropy_symm (T := e) ht.toMeasurePreserving
  have hb := H.symm.conditional hr ht.measurable hp
  rw [hs] at hb
  refine ⟨(ksEntropy μ T).toReal, ?_, (H.coding ht.toMeasurePreserving
    hr.toMeasurePreserving hp).exact ht (H.conditional ht hi hp) hb⟩
  rw [← (H.entropy ht.toMeasurePreserving hi hp).1, EReal.toReal_coe]

variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [StandardBorelSpace Y]
    [CompactSpace Y] [BorelSpace Y] {m : Measure Y} [IsProbabilityMeasure m]
    {g : Y ≃ Y} {π : X → Y} {D : Set Y} {δ : ℝ}

/-- For a measurable factor with matching rates the dimension gain is
the relative entropy times the sum of the reciprocal rates. The two
systems may have different expansivity scales. -/
theorem factor_exact (H : Bounds μ T S a b ε) (G : Bounds m g D a b δ)
    (ht : Ergodic T μ) (hg : Measurable g) (hp : MeasurePreserving π μ m)
    (h : Function.Semiconj π T g) :
    ∃ h₁ h₂ : ℝ, (h₁ : EReal) = ksEntropy μ T ∧ (h₂ : EReal) = ksEntropy m g ∧
      h₂ ≤ h₁ ∧ InvariantGraphs.LedrappierYoung.Exact μ (h₁ / a + h₁ / b) ∧
      InvariantGraphs.LedrappierYoung.Exact m (h₂ / a + h₂ / b) ∧
      measureDimH μ = measureDimH m + ENNReal.ofReal ((h₁ - h₂) / a + (h₁ - h₂) / b) ∧
      (measureDimH μ = measureDimH m ↔ h₁ = h₂) := by
  have hf := hp.ergodic_of_ergodic_semiconj ht hg h
  obtain ⟨h₁, he₁, ex⟩ := H.exact ht
  obtain ⟨h₂, he₂, ey⟩ := G.exact hf
  have hle : h₂ ≤ h₁ := by
    rw [← EReal.coe_le_coe_iff, he₁, he₂]
    exact ksEntropy_le_of_isFactorMap ⟨hp, hg, h.comp_eq⟩
      ht.toMeasurePreserving hf.toMeasurePreserving
  have hpos : 0 ≤ h₂ :=
    EReal.coe_nonneg.mp (he₂.symm ▸ ksEntropy_nonneg hf.toMeasurePreserving)
  have hd := sub_nonneg.mpr hle
  have ha := H.pos
  have hb := H.inv_pos
  have hfml : measureDimH μ = measureDimH m + ENNReal.ofReal ((h₁ - h₂) / a + (h₁ - h₂) / b) := by
    rw [ex.2.1, ey.2.1, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  refine ⟨h₁, h₂, he₁, he₂, hle, ex, ey, hfml, ⟨fun he => ?_, fun he => ?_⟩⟩
  · refine le_antisymm (le_of_not_gt fun hlt => ?_) hle
    have hfin : measureDimH m ≠ ∞ := ey.2.1.trans_ne ENNReal.ofReal_ne_top
    have hlt' := ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr
      (add_pos (div_pos (sub_pos.mpr hlt) ha) (div_pos (sub_pos.mpr hlt) hb))).ne'
    exact hlt'.ne (he.symm.trans hfml)
  · rw [ex.2.1, ey.2.1, he]

end InvariantGraphs.Bowen
