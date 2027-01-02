module

public import Billiards.RestartAnalyticDiscrete

/-!
# Exclusion of continuous encodings even for finite tapes

Keep the state and head fixed, and move a single nonblank symbol farther
and farther away. Continuity only at the blank tape, relative to the set
of finite tapes, suffices for the contradiction.
-/

@[expose] public section

noncomputable section
namespace Billiards.AnalyticObstruction

open Entropy Filter
open scoped Topology

variable {A : Type} [TopologicalSpace A]

def finiteTapes (a : A) : Set (ℤ → A) :=
  {t | ∃ N : ℕ, ∀ i : ℤ, N < i.natAbs → t i = a}

def single (a b : A) (n : ℕ) (i : ℤ) : A :=
  if i = ((n:ℤ)+1) then b else a

omit [TopologicalSpace A] in
theorem single_finite (a b : A) (n : ℕ) : single a b n ∈ finiteTapes a := by
  refine ⟨n+1, fun i hi => ?_⟩
  have h : i ≠ (n:ℤ)+1 := by omega
  simp [single, h]

theorem to_blank (a b : A) :
    Tendsto (single a b) atTop (𝓝[finiteTapes a] (fun _ => a)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr ?_, Eventually.of_forall (single_finite a b)⟩
  intro i
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop i.natAbs] with n hn
  have h : i ≠ (n:ℤ)+1 := by omega
  simp [single, h]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {S : Section E} {V : Set E}

theorem no_finite_tape_encoding (B : ∀ v : V, Rays O v.val)
    (ha : ∀ v, (B v).Analytic) (hg : ∀ v, (B v).Grazing)
    (hV : V.Finite) (ht : ∀ w ∈ V, S.transverse w)
    {a b : A} (hne : b ≠ a) (encode : (ℤ → A) → ℝ × E)
    (hc : ContinuousWithinAt encode (finiteTapes a) (fun _ => a))
    (maps : Set.MapsTo encode (finiteTapes a) (returning B S)) :
    ¬ Set.InjOn encode (finiteTapes a) := by
  intro hi
  have blank : (fun _ : ℤ => a) ∈ finiteTapes a := ⟨0, fun _ _ => rfl⟩
  have ev := (hc.tendsto.comp (to_blank a b)).eventually
    (isolated_phases B ha hg hV ht (maps blank))
  obtain ⟨n, hn⟩ := ev.exists
  have eq := hi (single_finite a b n) blank (hn (maps (single_finite a b n)))
  exact hne (by simpa [single] using congrFun eq ((n:ℤ)+1))

end Billiards.AnalyticObstruction
