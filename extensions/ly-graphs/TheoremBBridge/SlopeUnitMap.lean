import TheoremBBridge.SlopeUnitSpeed
import TheoremBBridge.SlopeFastLog

/-!
# Recovering arc distortion from the smooth derivative

Domination controls the fast direction along every sufficiently short
backward orbit segment. A C² map and the unit-speed condition therefore
supply the whole one-step distortion input for the arc construction.
-/

open Set Filter Manifold Bundle InvariantGraphs.ExampleProjective
open RenormalisationCLT.Pesin
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X : Type} [MetricSpace X] {E : X → H ≃L[ℝ] W}
    {f : X ≃ X} {A : X → W ≃L[ℝ] W} {d : X → Fin 3 → ℝ}
    {arc : X → ℝ → X} {t : ℝ}

theorem ArcParameter.past_dist (C : ArcParameter f arc)
    (hb : ∀ x s, |s| ≤ C.r → |C.back x s| ≤ |s|)
    (x : X) (s : ℝ) (hs : |s| ≤ C.r) (n : ℕ) :
    dist (f.symm^[n] x) (f.symm^[n] (arc x s)) ≤ C.B * |s| := by
  induction n generalizing x s with
  | zero =>
    have h := C.lip x 0 s (by simpa using C.hr.le) hs
    rw [C.origin, Real.dist_eq, zero_sub, abs_neg] at h
    exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, C.inverse _ _ hs]
    exact (ih _ _ ((hb x s hs).trans hs)).trans (mul_le_mul_of_nonneg_left
      (hb x s hs) (zero_le_one.trans C.hB))

/-- The logarithmic modulus needed in the mean value theorem follows
from the dominated splitting. -/
def ArcParameter.arcMap (C : ArcParameter f arc) (P : Motion f A E d) (G : FastGap d)
    (ht : 0 < t) (hu : ∀ x, Real.exp t ≤ |d x 2|)
    (hr : C.B * C.r ≤ G.ρ)
    (hder : ∀ x s, |s| ≤ C.r → |deriv (C.back x) s| * |d (f.symm (arc x s)) 2| = 1) :
    ArcMap f arc t (fun x => |d x 2|) := by
  have hB := zero_le_one.trans C.hB
  have hb (x : X) (s : ℝ) (hs : |s| ≤ C.r) : |C.back x s| ≤ |s| := by
    have h := C.contract hu hder x s 0 hs (by simpa using C.hr.le)
    rw [C.zero, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero] at h
    exact h.trans (mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)))
  refine C.toArcMap ht hu hder (mul_nonneg (P.logBound_nonneg G) hB) ?_
  intro x s hs
  rw [mul_assoc]
  exact P.log_change G (mul_nonneg hB (abs_nonneg _))
    ((mul_le_mul_of_nonneg_left hs hB).trans hr) (fun n => by
      simpa only [Function.iterate_succ_apply] using C.past_dist hb x s hs (n+1))

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

namespace LineFrame

variable {M : Type} [MetricSpace M] [ChartedSpace V(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [FiniteDimensional ℝ W] {α : ℝ}
    {Q : SmoothFrame 3 M W} {f : C1PlusHolderDiffeo I(3) M α}
    {E : M → H ≃L[ℝ] W} {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    [CompactSpace M] [IsContMDiffRiemannianBundle I(3) ∞ V(3) TX(3,M)]
    [Nonempty M] [IsRiemannianManifold I(3) M] {arc : M → ℝ → M}
    (P : LineFrame Q f E L)

omit [IsRiemannianManifold I(3) M] in
theorem fast_gap (hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x) :
    Nonempty (FastGap P.factor) := by
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(3) ∞ V(3) TX(3,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle V(3) TX(3,M) := ⟨g, hg.continuous, hg'⟩
  refine exists_fastGap ?_ ?_ ?_ ?_ <;> simp only [P.abs_factor]
  · exact (P.lines 1).continuous_expansion f.holder.1
  · exact (P.lines 2).continuous_expansion f.holder.1
  · exact P.fast
  · exact hsep

/-- A possibly shorter parameter interval works for the slope theorem.
The last two bounds allow a subsequent comparison with intrinsic balls. -/
theorem exists_arcMap (hf : ContMDiff I(3) I(3) 2 f)
    (C : ArcParameter f.toHomeomorph.toEquiv arc) (h : UnitSpeed 3 C (L 2))
    (ht : 0 < t) (hu : ∀ x, Real.exp t ≤ lineExpansion 3 f (L 2) x)
    (hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x) :
    ∃ B : ArcMap f.toHomeomorph.toEquiv arc t (fun x => |P.factor x 2|),
      B.r ≤ C.r ∧ 2 ≤ B.B := by
  obtain ⟨G⟩ := P.fast_gap hsep
  let K := max 2 C.B
  have hK : 0 < K := zero_lt_two.trans_le (le_max_left _ _)
  let r := min (C.r/2) (G.ρ/K)
  have hr : 0 < r := lt_min (half_pos C.hr) (div_pos G.hρ hK)
  have hr' : r < C.r := (min_le_left _ _).trans_lt (half_lt_self C.hr)
  let C' := C.restrict hr hr'.le
  have hK' : C'.B * C'.r ≤ G.ρ := (le_div_iff₀' hK).mp (min_le_right _ _)
  have hu' : ∀ x, Real.exp t ≤ |P.factor x 2| := fun x => (hu x).trans_eq (P.abs_factor _ _).symm
  have hder : ∀ x s, |s| ≤ C'.r → |deriv (C'.back x) s| *
      |P.factor (f.toHomeomorph.symm (arc x s)) 2| = 1 := by
    intro x s hs
    rw [P.abs_factor]
    exact h.derivative (P.lines 2) x s (hs.trans_lt hr')
  exact ⟨C'.arcMap (P.motion hf) G ht hu' hK' hder, hr'.le, le_max_left _ _⟩

end LineFrame

end

end LedrappierYoung.StrongArc
