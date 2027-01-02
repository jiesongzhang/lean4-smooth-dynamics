module

public import Billiards.ExpNames
public import Billiards.Quadrature
public import Billiards.EffectiveWeights
public import Billiards.Cutoff

@[expose] public section

/-!
# Effective smoothness of the fixed cutoff used in the optical corrections

This computes the normalization integral, the transition and the two
rescaled factors of the plateau. The program for derivatives is uniform
in the order. In particular it also works at the flat endpoints.
-/

namespace Billiards.Effective
open Rounding Optics.Gevrey

variable {X : Type} [Primcodable X] {g : ℝ → ℝ}

theorem SmoothName.apply {f : X → ℝ} (h : SmoothName g) (hf : Names f) :
    Names (fun x ↦ g (f x)) := by
  obtain ⟨μ,P,hm,hp,he⟩ := h
  obtain ⟨Q,hq,hd⟩ := hf
  have hs : Computable (fun z : X × ℕ ↦ μ (0,z.2)) :=
    hm.comp ((Computable.const 0).pair Computable.snd)
  have hv := hq.comp (Computable.fst.pair hs)
  refine ⟨fun z ↦ P (0,Q (z.1,μ (0,z.2)),z.2),
    hp.comp ((Computable.const 0).pair (hv.pair Computable.snd)),?_⟩
  intro x n
  simpa only [iteratedDeriv_zero] using he 0 n (f x) _ (hd x (μ (0,n)))

theorem integrate_all (h : AllOrders g) (hh : Sampled g) :
    Sampled (primitive g) := by
  obtain ⟨C,_,hc⟩ := h.order 2 (by norm_num)
  refine sample_primitive h.smooth hh (C := weight C 2 1) (fun x ↦ ?_)
  simpa only [iteratedDeriv_one] using hc 1 x

theorem transition_name : SmoothName transition := by
  have hu := integrate_all density_all density_sampled
  have h : Names (fun _ : Number ↦ mass) := by
    have hh := hu.reindex (show Computable (fun _ : Number ↦ ((1,0,0) : Number))
      from Computable.const _)
    simpa only [show real (1,0,0) = 1 by simp [real],mass] using hh
  have h₁ : Names (fun d : Number ↦ primitive density (real d)) := hu
  exact transition_all.effective ((h.inverse (fun _ ↦ mass_pos)).multiply h₁)

theorem cutoff_name : SmoothName cutoff := by
  have h₈ : Names (fun _ : Number ↦ (8:ℝ)) := by
    have h : Names (fun _ : Number ↦ real (8,0,0)) := Names.dyadic (Computable.const _)
    norm_num [real] at h
    exact h
  have h₃ : Names (fun _ : Number ↦ (3:ℝ)/2) := by
    have h : Names (fun _ : Number ↦ real (3,0,1)) := Names.dyadic (Computable.const _)
    convert h using 1
    funext _
    norm_num [real]
  have h₁₉ : Names (fun _ : Number ↦ (19:ℝ)/2) := by
    have h : Names (fun _ : Number ↦ real (19,0,1)) := Names.dyadic (Computable.const _)
    convert h using 1
    funext _
    norm_num [real]
  have hd : Names real := Names.dyadic Computable.id
  have hl := transition_name.apply ((h₈.multiply hd).add h₃)
  have hr := transition_name.apply ((h₈.neg.multiply hd).add h₁₉)
  exact cutoff_all.effective (hl.multiply hr)

end Billiards.Effective
