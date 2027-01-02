module

public import Billiards.FiniteSum
public import Billiards.EffectiveGluing

/-!
# Passing from samples of individual corrections to the whole graph

At scale N, pad a list of all visible beams with zeroes to length 2ᴺ.
The packing argument supplies this uniform size bound on a unit interval.
Only one program, uniform in N, the list index and the dyadic argument,
is needed for the entries.
-/

@[expose] public section
noncomputable section
namespace Billiards.Gluing
open Coding Billiards.Effective

variable {ι : Type} {B : ι → Beam} {f : ι → ℝ → ℝ} {C : ℕ → ℝ}
    {M : ℕ} {l : ι → ℕ} {lo hi : ℝ} {s : ℕ → Finset ι}

theorem Side.card_bound (H : Side B f lo hi M C l) (hh : hi-lo ≤ 1)
    (n : ℕ) (t : Finset ι) (ht : ∀ i ∈ t, l i ≤ n) :
    t.card ≤ 2^n := by
  have hb := Beam.sum_width B H.sep t lo hi H.bounds
    (fun i _ ↦ H.left i) (fun i _ ↦ H.right i)
  have hw : (∑ _i ∈ t, 1 / (2:ℝ)^n) ≤ ∑ i ∈ t, (B i).width := by
    refine Finset.sum_le_sum fun i hi' ↦ le_trans ?_ (H.small i)
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (ht i hi'))
  have ha := hw.trans (hb.trans hh)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,
    div_le_iff₀ (by positivity),one_mul] at ha
  exact_mod_cast ha

def item (f : ι → ℝ → ℝ) (t : Finset ι) (e : Fin t.card ≃ ↥t)
    (x : ℝ) (i : ℕ) : ℝ :=
  if h : i < t.card then f (e ⟨i,h⟩).val x else 0

theorem items_sum (f : ι → ℝ → ℝ) (t : Finset ι) (e : Fin t.card ≃ ↥t)
    (x : ℝ) (n : ℕ) (hn : t.card ≤ n) :
    (∑ i ∈ Finset.range n, item f t e x i) = (∑ a ∈ t, f a) x := by
  classical
  rw [← Finset.sum_subset (Finset.range_mono hn)
    (show ∀ i ∈ Finset.range n, i ∉ Finset.range t.card → item f t e x i = 0 from
      fun i _ h ↦ dite_eq_right (mt Finset.mem_range.mpr h))]
  rw [← Fin.sum_univ_eq_sum_range,Finset.sum_apply]
  simp only [item,Fin.isLt,↓reduceDIte]
  exact (Equiv.sum_comp e (fun i : ↥t ↦ f i.val x)).trans (Finset.sum_attach t (fun i ↦ f i x))

def EntrySamples (f : ι → ℝ → ℝ) (s : ℕ → Finset ι) : Prop :=
  ∃ e : ∀ N, Fin (s N).card ≃ ↥(s N),
    Names (fun z : (ℕ × Number) × ℕ ↦ item f (s z.1.1) (e z.1.1) (real z.1.2) z.2)

theorem EntrySamples.finite (h : EntrySamples f s) (hs : ∀ N, (s N).card ≤ 2^N) :
    FiniteSamples f s := by
  obtain ⟨e,he⟩ := h
  have hm : Computable (fun z : ℕ × Number ↦ 2^z.1) := Coding.Effective.twoPow Computable.fst
  obtain ⟨P,hp,hc⟩ := he.sum hm
  refine ⟨fun z ↦ P ((z.1,z.2.1),z.2.2),hp.comp
    ((Computable.fst.pair (Computable.fst.comp Computable.snd)).pair
      (Computable.snd.comp Computable.snd)),?_⟩
  intro N x n
  simpa only [items_sum f (s N) (e N) (real x) _ (hs N)] using hc (N,x) n

theorem Side.from_entries (H : Side B f lo hi M C l) (hh : hi-lo ≤ 1)
    (hs : ∀ N i, i ∈ s N ↔ l i ≤ N)
    (he : EntrySamples f s) (hc : EffectiveBounds C lo hi) :
    SmoothName (correction f) :=
  H.smooth_name s (fun N i ↦ (hs N i).mpr)
    (he.finite (fun N ↦ H.card_bound hh N _ (fun i ↦ (hs N i).mp))) hc

end Billiards.Gluing
