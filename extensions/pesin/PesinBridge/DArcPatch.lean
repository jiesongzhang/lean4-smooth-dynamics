module

public import PesinBridge.DArcFlow

/-!
# Positive area and the obstruction to a Lipschitz family of center curves

Continuity of the parametrization already gives positive area by the
intermediate value theorem. Combining this observation with the null
image theorem rules out Lipschitz parametrizations on a typical disk.
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal

namespace InvariantGraphs.CenterArc

variable {A : Set ℝ} {P : ℝ × ℝ → ℝ × ℝ} {T : ℝ}

/-- A continuous parametrization preserving the time coordinate, with
a nondegenerate interval of initial values, sweeps out positive area.
No uniqueness or differentiability of the curves is required. -/
theorem area_pos (hI : ∃ l r : ℝ, l < r ∧ Icc l r ⊆ A)
    (hT : 0 < T) (hc : ContinuousOn P (A ×ˢ Icc 0 T))
    (hstart : ∀ y ∈ A, (P (y,0)).2 = y)
    (htime : ∀ y ∈ A, ∀ t ∈ Icc 0 T, (P (y,t)).1 = t) :
    0 < volume (P '' (A ×ˢ Icc 0 T)) := by
  obtain ⟨l,r,hlr,hsub⟩ := hI
  obtain ⟨u,hlu,hur⟩ := exists_between hlr
  obtain ⟨v,huv,hvr⟩ := exists_between hur
  have hl := hsub (left_mem_Icc.mpr hlr.le)
  have hr := hsub (right_mem_Icc.mpr hlr.le)
  have h₀ := left_mem_Icc.mpr hT.le
  have hrow (y : ℝ) (hy : y ∈ A) : ContinuousOn (fun t => (P (y,t)).2) (Icc 0 T) :=
    hc.snd.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hy,ht⟩)
  have h₁ := (hrow l hl 0 h₀).eventually
    (gt_mem_nhds (show (P (l,0)).2 < u by rwa [hstart l hl]))
  have h₂ := (hrow r hr 0 h₀).eventually
    (lt_mem_nhds (show v < (P (r,0)).2 by rwa [hstart r hr]))
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhdsWithin_iff.mp (h₁.and h₂)
  have hp := (isOpen_Ioo.prod isOpen_Ioo).measure_pos (volume : Measure (ℝ × ℝ))
    ((nonempty_Ioo.mpr (lt_min hδ hT)).prod (nonempty_Ioo.mpr huv))
  refine hp.trans_le (measure_mono ?_)
  rintro ⟨t,y⟩ ⟨ht,hy⟩
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le,(lt_min_iff.mp ht.2).2.le⟩
  have htb : t ∈ ball (0:ℝ) δ := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact (lt_min_iff.mp ht.2).1
  obtain ⟨hlo,hhi⟩ := hs ⟨htb,ht'⟩
  have hv : ContinuousOn (fun z => (P (z,t)).2) (Icc l r) :=
    hc.snd.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hz => ⟨hsub hz,ht'⟩)
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hlr.le hv
    (show y ∈ Icc ((P (l,t)).2) ((P (r,t)).2) from
      ⟨(hlo.trans hy.1).le,(hy.2.trans hhi).le⟩)
  exact ⟨(z,t),⟨hsub hz,ht'⟩,Prod.ext (htime z (hsub hz) t ht') he⟩

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace X]
    {F : V → V} {z : V →L[ℝ] ℝ} {D K : ℝ}
    {proj : V → X} {f : X → X} {e : X → V} {d : X → ℝ}
    {chart : ℝ × ℝ → X} {W : Set (ℝ × ℝ)}

/-- The disk may depend on the full-measure set. Only the preimage of
the positive-rate set must be conull in the disk. -/
theorem InvariantLine.not_lipschitz (h : InvariantLine F proj f e d)
    (hf : Measurable f) (hd : Measurable d) (hchart : Measurable chart)
    (hD : ∀ p, |z (F p) - z p| ≤ D) (hK : 0 ≤ K)
    (hcone : ∀ x, 1 ≤ K * |z (e x)|) (hA : MeasurableSet A)
    (hI : ∃ l r : ℝ, l < r ∧ Icc l r ⊆ A) (hT : 0 < T)
    (hstart : ∀ y ∈ A, (P (y,0)).2 = y)
    (htime : ∀ y ∈ A, ∀ t ∈ Icc 0 T, (P (y,t)).1 = t)
    (harc : ∀ y ∈ A, ∃ γ : ℝ → V, ContDiff ℝ 1 γ ∧ Tangent proj e γ 0 T ∧
      ∀ t ∈ Icc 0 T, proj (γ t) = chart (P (y,t)))
    (hstay : MapsTo P (A ×ˢ Icc 0 T) W)
    (htyp : ∀ᵐ p ∂volume, p ∈ W → chart p ∈ positiveSet f d)
    (L : ℝ≥0) : ¬ LipschitzOnWith L P (A ×ˢ Icc 0 T) := by
  intro hL
  have hn := h.area_null hf hd hchart hD hK hcone hA hT.le hL harc
  apply (area_pos hI hT hL.continuousOn hstart htime).ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [htyp,measure_eq_zero_iff_ae_notMem.mp hn] with p hp hp'
  exact fun hmem => hp' ⟨hmem,hp (hstay.image_subset hmem)⟩

end InvariantGraphs.CenterArc
