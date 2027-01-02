module

public import Billiards.Gluing

/-!
# Flatness and a uniform modulus in each derivative norm

At a fixed point at most one summand in a derivative series is nonzero.
The number of retained terms never enters the truncation bound.
-/

@[expose] public section
noncomputable section
open scoped ContDiff Topology
open Filter
namespace Billiards.Gluing
open Coding

variable {ι : Type*} {B : ι → Beam} {f : ι → ℝ → ℝ}
    {lo hi : ℝ} {M : ℕ} {C : ℕ → ℝ} {l : ι → ℕ}

namespace Side
variable (S : Side B f lo hi M C l)
include S

theorem zero_near (i : ι) {x : ℝ} (hx : x ∉ (B i).enlarged) :
    f i =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  have hu : IsClosed (B i).enlarged := isClosed_Icc
  filter_upwards [hu.isOpen_compl.mem_nhds hx] with y hy
  exact S.support _ _ hy

theorem flat_term (k : ℕ) (i : ι) {x : ℝ} (hx : x ∉ (B i).enlarged) :
    iteratedFDeriv ℝ k (f i) x = 0 := by
  rw [← norm_eq_zero,norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    (S.zero_near i hx).iteratedDeriv_eq k]
  change ‖iteratedDeriv k (0 : ℝ → ℝ) x‖ = 0
  rw [iteratedDeriv_const_zero,norm_zero]

theorem series (k : ℕ) (x : ℝ) :
    iteratedFDeriv ℝ k (correction f) x = ∑' i, iteratedFDeriv ℝ k (f i) x :=
  iteratedFDeriv_tsum_apply (N := ⊤) (v := fun j i ↦ major C M j * (B i).width)
    S.smooth (fun _ _ ↦ S.width_summable.mul_left _)
    (fun j i y _ ↦ S.dominates j i y) (k := k) le_top x

theorem flat (k : ℕ) {x : ℝ} (hx : ∀ i, x ∉ (B i).enlarged) :
    iteratedDeriv k (correction f) x = 0 := by
  rw [← norm_eq_zero,← norm_iteratedFDeriv_eq_norm_iteratedDeriv,S.series k x]
  simp only [fun i ↦ S.flat_term k i (hx i), tsum_zero,norm_zero]

theorem single_norm (k : ℕ) (i : ι) {x : ℝ} (hx : x ∈ (B i).enlarged) :
    ‖iteratedDeriv k (correction f) x‖ = ‖iteratedDeriv k (f i) x‖ := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv,S.series k x,
    tsum_eq_single i,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact fun j hj ↦ S.flat_term k j
    (fun hy ↦ Set.disjoint_left.mp (S.sep hj).disjoint hy hx)

variable [DecidableEq ι]

theorem remainder (s : Finset ι) :
    Side B (fun i ↦ if i ∈ s then 0 else f i) lo hi M C l := by
  refine { S with smooth := ?_, support := ?_, derivative := ?_ }
  · intro i
    split
    · exact contDiff_const
    · exact S.smooth i
  · intro i x h
    split
    · rfl
    · exact S.support i x h
  · intro k i x
    split
    · rw [iteratedDeriv_const_zero,norm_zero]
      exact (norm_nonneg _).trans (S.derivative k i x)
    · exact S.derivative k i x

theorem remainder_eq (s : Finset ι) :
    correction (fun i ↦ if i ∈ s then 0 else f i) = correction f - ∑ i ∈ s, f i := by
  funext x
  rw [Pi.sub_apply,Finset.sum_apply,eq_sub_iff_add_eq]
  by_cases h : ∃ i, x ∈ (B i).enlarged
  · obtain ⟨i,hi⟩ := h
    have hh : ∀ j : ι, j ≠ i → f j x = 0 := fun j hj ↦ S.support j x
      (fun hy ↦ Set.disjoint_left.mp (S.sep hj).disjoint hy hi)
    rw [(S.remainder s).on_beam i hi,S.on_beam i hi]
    by_cases hi' : i ∈ s
    · rw [ite_eq_left hi',Finset.sum_eq_single_of_mem i hi' (fun j _ ↦ hh j)]
      exact zero_add _
    · rw [ite_eq_right hi',Finset.sum_eq_zero (fun j hj ↦ hh j (fun he ↦ hi' (he ▸ hj))),add_zero]
  · push Not at h
    have eq : ∀ i, f i x = 0 := fun i ↦ S.support i x (h i)
    have eq' : ∀ i, (if i ∈ s then (0 : ℝ → ℝ) else f i) x = 0 :=
      fun i ↦ (S.remainder s).support i x (h i)
    simp only [correction,eq,eq',tsum_zero,Finset.sum_const_zero,add_zero]

end Side
end Billiards.Gluing
