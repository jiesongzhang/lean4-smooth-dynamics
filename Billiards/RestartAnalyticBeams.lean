module

public import Billiards.RestartAnalyticFrame
public import Billiards.RestartAnalyticPhysical

/-! # All rays of a matched beam are first returns in one direction -/

@[expose] public section

noncomputable section
namespace Billiards.Flow.Family

open Billiards.AnalyticObstruction Billiards.Entropy Billiards.Optics Billiards.Coding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {δ : ℝ} {f : Frame E} {I : Type} {W : Matching I}
  (F : Family O f δ W)

include F in
theorem window_return (i : I) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    aim f ((W.src i).point x) ∈ launches O (windowSection f δ) {-f.H} := by
  refine ⟨onWindow (F.src i x hx), rfl, F.time i, aim f ((W.dst i).point x),
    ⟨?_, zero_lt_one.trans_le (F.lower i), onWindow (F.dst i x hx), ?_⟩, rfl⟩
  · have zero : Clear O (aim f ((W.dst i).point x)) 0 :=
      ⟨le_rfl, fun _ hu hv => (hu.not_ge hv).elim⟩
    have a := (F.through i x hx 0 le_rfl _).mpr (At.free zero)
    rwa [add_zero, advance_zero] at a
  · intro s hs hlt q hq hon
    obtain ⟨r, hr, hsample⟩ := F.observe i x hx s hs.le hlt
    rw [hq.unique hr] at hon
    exact hsample.1 hs hon.1 hon.2

end Billiards.Flow.Family
