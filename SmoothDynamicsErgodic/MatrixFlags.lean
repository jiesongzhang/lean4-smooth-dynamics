/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import ErgodicTheory.TwoSided.Splitting
public import SmoothDynamics.GrowthTransport

/-!
# Matrix Oseledets splitting indexed by real rates

The index set is all of ℝ. Missing exponents have zero space. At almost every
point the slow growth sublevels agree at *every* threshold with the sum of
the corresponding exponent spaces. In particular forward and backward
growth single out a pure rate, including thresholds outside the spectrum.
-/

@[expose] public section

open MeasureTheory Filter ErgodicTheory
open SmoothDynamics.GrowthTransport SmoothDynamics.QuotientFlags
open scoped Topology

namespace SmoothDynamics.MatrixFlags

section Linear
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Zero extension of a finite family of exponent spaces. -/
noncomputable def extend {k : ℕ} (lam : Fin k → ℝ)
    (V : Fin k → Submodule ℝ E) (a : ℝ) : Submodule ℝ E :=
  band V {i | lam i = a}

variable {k : ℕ} {lam : Fin k → ℝ} {V : Fin k → Submodule ℝ E}

theorem extend_eq (h : Function.Injective lam) (i : Fin k) :
    extend lam V (lam i) = V i := by
  simp [extend, band, h.eq_iff]

theorem extend_missing {a : ℝ} (h : a ∉ Set.range lam) :
    extend lam V a = ⊥ :=
  iSup₂_eq_bot.mpr fun i hi => (h ⟨i, hi⟩).elim

theorem extend_indep (h : iSupIndep V) : iSupIndep (extend lam V) := by
  refine iSupIndep_def.mpr fun a => ?_
  have hd : Disjoint {i | lam i = a} {i | lam i ≠ a} :=
    Set.disjoint_left.mpr fun _ hi hn => hn hi
  refine (h.disjoint_biSup_biSup hd).mono_right (iSup₂_le fun b hb => ?_)
  exact band_mono V (fun i hi => (show lam i = b from hi).trans_ne hb)

theorem extend_top (h : iSup V = ⊤) : iSup (extend lam V) = ⊤ := by
  refine top_unique (h ▸ ?_ : ⊤ ≤ iSup (extend lam V))
  exact iSup_le fun i => le_iSup_of_le (lam i)
    (le_biSup V (show i ∈ {j | lam j = lam i} from rfl))

/-- Ultrametric growth precludes cancellation across distinct rates.
The order of the labels can also be reversed, for the backward cocycle. -/
theorem slow_eq_band {U : ℝ → Submodule ℝ E} {g : E → ℝ} {e : ℝ → ℝ}
    (hg : IsUltrametricGrowth g) (he : Function.Injective e)
    (ht : iSup U = ⊤) (hp : ∀ i, ∀ v ∈ U i, v ≠ 0 → g v = e i)
    (t : ℝ) : hg.sublevel t = band U {i | e i ≤ t} := by
  refine le_antisymm ?_ (iSup₂_le fun i hi v hv => ?_)
  · intro v hv
    rcases (hg.mem_sublevel t v).mp hv with rfl | h
    · exact Submodule.zero_mem _
    by_cases hz : v = 0
    · rw [hz]
      exact Submodule.zero_mem _
    obtain ⟨f, hf, heq⟩ := (Submodule.mem_iSup_iff_exists_finsupp U v).mp
      (by rw [ht]; exact Submodule.mem_top)
    change ∑ i ∈ f.support, f i = v at heq
    have hne : f.support.Nonempty := by
      by_contra! hem
      exact hz (by simpa [hem] using heq.symm)
    have hf' : ∀ i ∈ f.support, f i ≠ 0 := fun _ => Finsupp.mem_support_iff.mp
    have hinj : Set.InjOn (g ∘ f) f.support := by
      intro i hi j hj hij
      exact he ((hp i _ (hf i) (hf' i hi)).symm.trans
        (hij.trans (hp j _ (hf j) (hf' j hj))))
    have hs := (hg.sum_ne_zero_and_g_eq_sup' hne hf' hinj).2
    rw [heq] at hs
    rw [← heq]
    refine Submodule.sum_mem _ (fun i hi => ?_)
    have hil : e i ≤ t := by
      rw [← hp i _ (hf i) (hf' i hi)]
      exact (Finset.le_sup' (fun j => g (f j)) hi).trans (hs.symm.le.trans h)
    exact (le_biSup U (show i ∈ {j | e j ≤ t} from hil)) (hf i)
  · by_cases hv0 : v = 0
    · exact (hg.mem_sublevel t v).mpr (.inl hv0)
    exact (hg.mem_sublevel t v).mpr (.inr ((hp i _ hv hv0).le.trans hi))

end Linear

variable {M : Type*} [MeasurableSpace M] {d : ℕ}
    {m : Measure M} [IsProbabilityMeasure m] {T : M ≃ᵐ M}

noncomputable def forward (A : M → Matrix (Fin d) (Fin d) ℝ) (T : M ≃ᵐ M)
    (x : M) (v : EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle A T n x) v‖

noncomputable def backward (A : M → Matrix (Fin d) (Fin d) ℝ) (T : M ≃ᵐ M)
    (x : M) (v : EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle A T n (T.symm^[n] x))⁻¹ v‖

theorem backward_eq (A : M → Matrix (Fin d) (Fin d) ℝ) (T : M ≃ᵐ M)
    (x : M) (v : EuclideanSpace ℝ (Fin d)) :
    backward A T x v = forward (backwardGen A T) T.symm x v := by
  funext n
  rw [backward, forward, cocycle_backwardGen]

theorem forward_pos {A : M → Matrix (Fin d) (Fin d) ℝ} (hinv : ∀ x, (A x).det ≠ 0)
    (T : M ≃ᵐ M) (x : M) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0)
    (n : ℕ) : 0 < forward A T x v n := by
  apply norm_pos_iff.mpr
  intro h
  have hi : Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle A T n x)⁻¹
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle A T n x) v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul,
      Matrix.nonsing_inv_mul _ (Ne.isUnit (det_cocycle_ne_zero hinv n x)), map_one,
      one_apply_eq_self]
  rw [h, map_zero] at hi
  exact hv hi.symm

/-- The one-sided filtration gives true limits on every nonzero vector,
including sums of vectors in distinct Oseledets spaces. -/
theorem ae_forward (hT : Ergodic T m) (A : M → Matrix (Fin d) (Fin d) ℝ)
    (hinv : ∀ x, (A x).det ≠ 0) (hm : Measurable A)
    (hi : IntegrableLogNorm A m) (hi' : IntegrableLogNorm (fun x => (A x)⁻¹) m) :
    ∀ᵐ x ∂m, ∀ v, v ≠ 0 → HasRate (forward A T x v) (lambdaBar A T x v) := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact ae_of_all _ fun _ _ hv => (hv (Subsingleton.elim _ _)).elim
  let : NeZero d := ⟨hd⟩
  obtain ⟨lam, _, _, V, _, h⟩ := oseledets_filtration_dims hT A hinv hm hi hi'
  filter_upwards [h] with x hx v hv
  obtain ⟨h0, hlast, _, _, hlim, _⟩ := hx
  have hex : ∃ i : Fin (numExp lam d), v ∈ V i.castSucc x ∧ v ∉ V i.succ x := by
    by_contra! hbad
    have hall : ∀ i, v ∈ V i x := by
      refine Fin.induction ?_ (fun i ih => hbad i ih)
      rw [h0]
      exact Submodule.mem_top
    exact hv (by simpa [hlast] using hall (Fin.last (numExp lam d)))
  obtain ⟨i, hv₁, hv₂⟩ := hex
  have ht := hlim i v hv₁ hv₂
  have he : lambdaBar A T x v = expEnum lam d i := ht.limsup_eq
  rw [he]
  exact ⟨Eventually.of_forall (forward_pos hinv T x hv), ht⟩

/-- Both directions on one common regular set. The inequalities on the
forward and backward rates force membership in the indicated exponent
space. The forward flag is identified with the growth filtration. -/
theorem ae_flags (hT : Ergodic T m) (A : M → Matrix (Fin d) (Fin d) ℝ)
    (hinv : ∀ x, (A x).det ≠ 0) (hm : Measurable A)
    (hi : IntegrableLogNorm A m) (hi' : IntegrableLogNorm (fun x => (A x)⁻¹) m) :
    ∀ᵐ x ∂m, ∃ U : ℝ → Submodule ℝ (EuclideanSpace ℝ (Fin d)),
      iSup U = ⊤ ∧ iSupIndep U ∧
      (∀ i, ∀ v ∈ U i, v ≠ 0 →
        HasRate (forward A T x v) i ∧ HasRate (backward A T x v) (-i)) ∧
      (∀ v, v ≠ 0 → ∃ r s, HasRate (forward A T x v) r ∧
        HasRate (backward A T x v) s ∧ ∀ i, r ≤ i → s ≤ -i → v ∈ U i) ∧
      (∀ t, {v | v = 0 ∨ lambdaBar A T x v ≤ t} = ↑(band U (Set.Iic t))) := by
  obtain ⟨k, lam, E, hanti, _, hs⟩ := oseledets_splitting hT A hinv hm hi hi'
  obtain ⟨hb, hmb, hib, hib'⟩ := backwardData_of hinv hm hT.toMeasurePreserving hi hi'
  filter_upwards [hs, ae_forward hT A hinv hm hi hi',
      ae_forward hT.symm _ hb hmb hib hib',
      isUltrametricGrowth_lambdaBar hT hinv hm hi hi',
      isUltrametricGrowth_lambdaBar hT.symm hb hmb hib hib'] with x hx hf hback hg hg'
  obtain ⟨hd, _, _, hl⟩ := hx
  let U := extend lam (fun i => E i x)
  have ht : iSup U = ⊤ := extend_top hd.submodule_iSup_eq_top
  have hu : iSupIndep U := extend_indep hd.submodule_iSupIndep
  have hp : ∀ i, ∀ v ∈ U i, v ≠ 0 →
      HasRate (forward A T x v) i ∧ HasRate (backward A T x v) (-i) := by
    intro i v hv hv0
    by_cases hi : i ∈ Set.range lam
    · obtain ⟨j, rfl⟩ := hi
      unfold U at hv
      rw [extend_eq hanti.injective] at hv
      exact ⟨⟨(hf v hv0).1, (hl j v hv hv0).1⟩,
        ⟨by rw [backward_eq]; exact (hback v hv0).1, (hl j v hv hv0).2⟩⟩
    · unfold U at hv
      rw [extend_missing hi, Submodule.mem_bot] at hv
      exact (hv0 hv).elim
  have hF : ∀ t, hg.sublevel t = band U (Set.Iic t) :=
    slow_eq_band hg Function.injective_id ht fun i v hv hv0 =>
      (hp i v hv hv0).1.2.limsup_eq
  have hB : ∀ t, hg'.sublevel (-t) = band U (Set.Ici t) := by
    intro t
    have hbnd := slow_eq_band hg' (e := fun i => -i) neg_injective ht
      (fun i v hv hv0 => by
        have h := (hp i v hv hv0).2
        rw [backward_eq] at h
        exact h.2.limsup_eq) (-t)
    simp only [neg_le_neg_iff] at hbnd
    exact hbnd
  refine ⟨U, ht, hu, hp, ?_, fun t => congrArg SetLike.coe (hF t)⟩
  intro v hv
  refine ⟨_, lambdaBar (backwardGen A T) T.symm x v, hf v hv, ?_, ?_⟩
  · rw [backward_eq]
    exact hback v hv
  · intro i h₁ h₂
    have hv₁ : v ∈ hg.sublevel i := (hg.mem_sublevel i v).mpr (.inr h₁)
    have hv₂ : v ∈ hg'.sublevel (-i) := (hg'.mem_sublevel (-i) v).mpr (.inr h₂)
    rw [hF] at hv₁
    rw [hB] at hv₂
    have hv₃ : v ∈ band U (Set.Iic i) ⊓ band U (Set.Ici i) := ⟨hv₁, hv₂⟩
    rw [band_inf_band hu, Set.Iic_inter_Ici] at hv₃
    simpa [band] using hv₃

end SmoothDynamics.MatrixFlags
