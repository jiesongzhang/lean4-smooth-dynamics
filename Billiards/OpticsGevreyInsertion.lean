module

public import Billiards.OpticsGevreyBeams

@[expose] public section

/-!
# Simultaneous Gevrey insertion

A single depth works for both families of intervals, with every
derivative controlled at each order greater than one, and with both
germs fixed at all closed beam endpoints.
-/

noncomputable section

open Set Filter Topology

namespace Billiards.Optics.Gevrey

open Coding

variable {ι : Type} {W : Matching ι} {l : ι → ℕ} {K δ : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Frame E} {ρ : ℝ} {A B : ℝ → ℝ}

/-- The normalized disks can depend on the selected depth. -/
theorem insert (ha : Gluing.Placement W.src (-δ) δ l)
    (hb : Gluing.Placement W.dst (-δ) δ l) (hr : δ ≤ 1/2)
    (h : ∀ M, Branches f ρ A B K W l M) (m : ℕ) {η : ℝ} (he : 0 < η) :
    ∃ (M : ℕ) (U V : ℝ → ℝ), m ≤ M ∧ AllOrders U ∧ AllOrders V ∧
      (∀ k ≤ 2, ∀ x, ‖iteratedDeriv k U x‖ < η ∧ ‖iteratedDeriv k V x‖ < η) ∧
      (∀ k x, (∀ i, x ∉ (W.src i).enlarged) → iteratedDeriv k U x = 0) ∧
      (∀ k x, (∀ i, x ∉ (W.dst i).enlarged) → iteratedDeriv k V x = 0) ∧
      ∃ F G : ι → ℂ → ℂ,
        (∀ i x, x ∈ (W.src i).body → U =ᶠ[𝓝 x] Gluing.errorAt (W.src i) (F i)) ∧
        (∀ i x, x ∈ (W.dst i).body → V =ᶠ[𝓝 x] Gluing.errorAt (W.dst i) (G i)) ∧
        ∀ i, ∃ v : Window,
          v.a = ((W.src i).left,(W.dst i).left) ∧
          v.b = ((W.src i).width,(W.dst i).width) ∧
          f.Beam ρ (last M (l i)) v
            (fun y => A y + Gluing.errorAt (W.src i) (F i) y)
            (fun z => B z + Gluing.errorAt (W.dst i) (G i) z) := by
  obtain ⟨C,hC,hc⟩ := cutoff_all.order 2 (by norm_num)
  obtain ⟨M,hm,hs⟩ := Gluing.choose_depth (weight (2*(C*max 2 (4*K))) 2) (δ- -δ) m he
  obtain ⟨F,G,hF,hG,hbeam⟩ := h M
  have u := hF.uniform_side ha hC hc
  have v := hG.uniform_side hb hC hc
  have hw : δ - -δ ≤ 1 := by linarith
  exact ⟨M,_,_,hm,hF.all_orders ha hw,hG.all_orders hb hw,fun k hk x =>
    ⟨(u.sum_bound k x).trans_lt (hs k hk),(v.sum_bound k x).trans_lt (hs k hk)⟩,
    fun k _ hx => u.flat k hx,fun k _ hx => v.flat k hx,F,G,
    fun i _ hx => hF.agrees ha i hx, fun i _ hx => hG.agrees hb i hx,hbeam⟩

end Billiards.Optics.Gevrey
