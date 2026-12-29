import TheoremBBridge.NeutralMarker
import LedrappierYoung.DelayedFlag

/-!
# Delayed charts for the positive flag

In the argument of `DelayedControl`, select representatives of the
intersection of the observed past with the terminal leaf. The delay is
constant on each class, as required by the pullback of the coordinates.
The preliminary code need only represent the classes on a conull set.
-/

open MeasureTheory Set Filter SmoothDynamics.FastLeaves SmoothDynamics.Subordinate

namespace LedrappierYoung.Recurrent

variable {X I : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ X} {w : X → I} {U Y : Set X}
    {a b f s ζ τ t χ σ : ℝ} {m : ℕ} {pairs : X → X → Prop}
    [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]

theorem LocalControl.on_leaf (L : LocalControl μ T m τ a b f ζ)
    (ht : Measurable T) (hbwd : Measurable T.symm)
    (hi : ∃ M : ℝ, 0 < M ∧ ∀ x y, dist (T.symm x) (T.symm y) ≤ M * dist x y)
    (hd : LeafDecay μ T w t s) (htτ : t ≤ τ)
    (hs : ζ < s) (ha : 0 < a) (hb : 0 < b) (hf : 0 < f)
    (hp : ∀ x y, pairs x y → past T w x = past T w y ∧ y ∈ leaf T τ x) :
    ∃ V : Set X, MeasurableSet V ∧ (∀ᵐ x ∂μ, x ∈ V) ∧ ControlAt T V pairs m a b f := by
  obtain ⟨U, c, C, hu, hfull, hcm, hC, hc, hdec⟩ := hd
  obtain ⟨Y, ρ, hy, hyf, hyv, hm, hρ, hj, hlocal⟩ := L
  obtain ⟨z₀, hz₀, hzgood⟩ := ae_section hcm (hu.inter hy) (hfull.and hyf)
  let z := z₀ ∘ c
  have hz : Measurable z := hz₀.comp hcm
  let V := U ∩ {x | z x ∈ U ∩ Y ∧ c (z x) = c x}
  have hV : MeasurableSet V :=
    hu.inter ((hz (hu.inter hy)).inter (measurableSet_eq_fun (hcm.comp hz) hcm))
  have hgood (x : X) (hx : x ∈ V) : z x ∈ U ∩ Y ∧ c (z x) = c x := hx.2
  obtain ⟨N, hN, htrack⟩ := tracking_delay hs hm hρ hj hC hc
  have hprev : MapsTo T.symm Y Y := by
    intro x hx
    rwa [← hyv, T.apply_symm_apply]
  let P (x y : X) := pairs x y ∧ c x = c y
  have heq (x y) (h : P x y) : z x = z y := congrArg z₀ h.2
  refine ⟨V, hV, hfull.and hzgood, ?_⟩
  suffices h : ControlAt T V P m a b f by
    obtain ⟨π, B, hπ, hp', hB, hb', h⟩ := h
    refine ⟨π, B, hπ, hp', hB, hb', fun x hx y hy hxy => h x hx y hy ⟨hxy, ?_⟩⟩
    exact (hdec x hx.1 y hy.1).1.mpr ⟨(hp _ _ hxy).1, leaf_antitone htτ (hp _ _ hxy).2⟩
  refine ControlAt.pullback hbwd hi ha hb hf (hN.comp hz)
    (fun x y h => congrArg N (heq x y h)) ?_
  intro n
  have htn := ht.iterate n
  have hinv := (show Function.LeftInverse T.symm T from T.symm_apply_apply).iterate n
  refine hlocal _ (fun x => T.symm^[n] (z (T^[n] x))) _
    ((htn hV).inter (measurableSet_eq_fun ((hN.comp hz).comp htn) measurable_const))
    ((hbwd.iterate n).comp (hz.comp htn)) ?_ ?_ ?_ ?_
  · exact fun x hx => hprev.iterate n (hgood _ hx.1).1.2
  · intro x hx
    obtain ⟨h₁, h₂⟩ := hgood _ hx.1
    have h := htrack _ _ ((hdec _ h₁.1 _ hx.1.1).2 h₂)
    have hn : N (z (T^[n] x)) = n := hx.2
    rw [hn, hinv x] at h
    exact h
  · exact fun _ _ _ _ h => congrArg (T.symm^[n]) (heq _ _ h)
  · intro x _ y _ h
    have hh := leaf_shift (hp (T^[n] x) (T^[n] y) h.1).2 n
    rw [hinv x, hinv y] at hh
    exact hh


theorem LeafDecay.band (D : LeafDecay μ T w t s)
    (ht : Measurable T) (hbwd : Measurable T.symm)
    (hi : ∃ M : ℝ, 0 < M ∧ ∀ x y, dist (T.symm x) (T.symm y) ≤ M * dist x y)
    (htτ : t ≤ τ) (hs : ζ < s)
    (hp : ∀ x y, pairs x y → past T w x = past T w y ∧ y ∈ leaf T τ x)
    (hg : max 0 τ < χ) (hσ : χ < σ) (hf : σ < f)
    (L : ∀ a b : ℝ, max 0 τ < a → a < χ → χ < b → b < σ →
      LocalControl μ T m τ a b f ζ) :
    ∃ V : Set X, MeasurableSet V ∧ (∀ᵐ x ∂μ, x ∈ V) ∧ Band T V pairs m χ σ := by
  have hχ := (max_lt_iff.mp hg).1
  obtain ⟨V, hm, hv, h⟩ := common_band (μ := μ) (σ := σ) hg (fun a b ha ha' hb hb' =>
    (L _ _ ha ha' hb hb').on_leaf ht hbwd hi D htτ hs (max_lt_iff.mp ha).1
      (hχ.trans hb) ((hχ.trans hσ).trans hf) hp)
  exact ⟨V, hm, hv, hσ, f, hf, h⟩


section Flag

variable {q : ℕ} {τ χ f : ℕ → ℝ} {m : ℕ → ℕ}

theorem DelayedFlag.on_leaf (H : DelayedFlag μ T q τ χ f m ζ)
    (ht : Ergodic T μ) (hb : Continuous T.symm)
    (hi : ∃ M : ℝ, 0 < M ∧ ∀ x y, dist (T.symm x) (T.symm y) ≤ M * dist x y)
    (hd : LeafDecay μ T w (τ q) s) (hs : ζ < s)
    (hu : MeasurableSet U) (hf : ∀ᵐ x ∂μ, x ∈ U) :
    ∃ V : Set X, V ⊆ U ∧ BackwardFlag μ T w V q τ χ m := by
  have hle (i : ℕ) (hi : i < q) : τ q ≤ τ (i+1) := by
    suffices h : ∀ n, i+1 ≤ n → n ≤ q → τ n ≤ τ (i+1) from h q hi le_rfl
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ n _ ih =>
      intro hn
      exact ((max_lt_iff.mp (H.gap _ hn)).2.trans (H.above _ hn)).le.trans (ih (by omega))
  have level (i : Fin q) := hd.band ht.measurable hb.measurable hi (hle _ i.isLt) hs
    (pairs := relation T w τ (i.val+1)) (fun _ _ h => h)
    (H.gap _ i.isLt) (H.above _ i.isLt) (H.margin _ i.isLt) (H.controls _ i.isLt)
  choose W hW hwf hwc using level
  let S : X ≃ᵐ X := ⟨T, ht.measurable, hb.measurable⟩
  have hg : ∀ᵐ x ∂μ, x ∈ U ∩ ⋂ i, W i :=
    hf.and ((ae_all_iff.mpr hwf).mono fun _ h => mem_iInter.mpr h)
  obtain ⟨V, hV, hv, hsub, hinv⟩ := invariant_core (T := T) ht.toMeasurePreserving
    (ht.toMeasurePreserving.symm S) (hu.inter (MeasurableSet.iInter hW)) hg
  refine ⟨V, hsub.trans inter_subset_left, hV, hv, hinv, H.top, H.gap, ?_⟩
  intro i hi
  let j : Fin q := ⟨i,hi⟩
  have hj : V ⊆ W j := fun _ hx => mem_iInter.mp (hsub hx).2 j
  obtain ⟨hχ, t, ht', h⟩ := hwc j
  refine ⟨hχ, t, ht', ?_⟩
  intro a b ha ha' hb hb'
  obtain ⟨π,L,hπ,hp,hL,hl,hp'⟩ := h a b ha ha' hb hb'
  exact ⟨π,L,hπ,hp,hL,hl,fun x hx y hy => hp' x (hj hx) y (hj hy)⟩


end Flag

end LedrappierYoung.Recurrent
