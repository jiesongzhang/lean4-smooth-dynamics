module

public import Billiards.RestartAnalyticGrazing
public import Billiards.RestartAnalyticSection

/-!
# Discreteness for finitely many transverse directions

Analytic uniqueness on the full secant interval rules out each fixed
reflection count and output direction on a punctured neighborhood. A
transverse return persists on the same flight, so no larger count need
be considered there. The argument permits earlier returns nearby.
-/

@[expose] public section

noncomputable section
namespace Billiards.AnalyticObstruction

open Entropy Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {v : E} {B : Rays O v} {S : Section E} {V : Set E}

theorem Rays.avoid (A : B.Analytic) (G : B.Grazing) {x : ℝ} (hx : x ∈ B.J)
    {n : ℕ} (hn : 0 < n) (w : E) :
    ∀ᶠ y in 𝓝[≠] x, B.u n y ≠ w := by
  by_contra h
  have hw : AnalyticOnNhd ℝ (fun _ : ℝ => w) B.J := fun _ _ => analyticAt_const
  exact G.nonconstant hn w ((A.velocity n).eqOn_of_preconnected_of_frequently_eq
    hw B.connected hx h)

theorem Rays.isolated (A : B.Analytic) (G : B.Grazing) (hV : V.Finite)
    (ht : ∀ w ∈ V, S.transverse w) {x : ℝ} (hx : B.Accepted S V x) :
    ∀ᶠ y in 𝓝 x, B.Accepted S V y → y = x := by
  obtain ⟨hx, _, _, n, hn, hit, hw, _⟩ := hx
  let _ := hV.fintype
  have exclusion : ∀ᶠ y in 𝓝[≠] x, ∀ j : Fin n, ∀ w : V, B.u (j.val+1) y ≠ w.val :=
    eventually_all.mpr fun j => eventually_all.mpr fun w =>
      Rays.avoid A G hx (Nat.succ_pos _) w.val
  have persist := Rays.persists A hx hit (ht _ hw)
  rw [eventually_nhdsWithin_iff] at exclusion
  filter_upwards [persist, exclusion] with y hy he
  rintro ⟨_, _, _, m, hm, _, hw', first⟩
  by_contra hne
  have hmn : m ≤ n := le_of_not_gt fun h => first n hn h hy
  exact he hne ⟨m-1, by omega⟩ ⟨_, hw'⟩ (by
    change B.u (m-1+1) y = B.u m y
    rw [Nat.sub_add_cancel hm])

/-- The phase data consist of the initial section parameter and velocity. -/
def returning (B : ∀ v : V, Rays O v.val) (S : Section E) : Set (ℝ × E) :=
  {p | ∃ v : V, p.2 = v.val ∧ (B v).Accepted S V p.1}

theorem isolated_phases (B : ∀ v : V, Rays O v.val)
    (A : ∀ v, (B v).Analytic) (G : ∀ v, (B v).Grazing)
    (hV : V.Finite) (ht : ∀ w ∈ V, S.transverse w)
    {p : ℝ × E} (hp : p ∈ returning B S) :
    ∀ᶠ q in 𝓝 p, q ∈ returning B S → q = p := by
  obtain ⟨u, hu, h⟩ := hp
  have h₁ := (continuous_fst.continuousAt (x := p)).eventually
    (Rays.isolated (A u) (G u) hV ht h)
  have h₂ : ∀ᶠ w in 𝓝 p.2, w ∈ V → w = p.2 := by
    have live : (V \ {p.2}).Finite := hV.subset Set.sdiff_subset
    have hp' : p.2 ∈ (V \ {p.2})ᶜ := fun hh => hh.2 rfl
    filter_upwards [live.isClosed.isOpen_compl.mem_nhds hp'] with w hw
    exact fun hmem => Classical.byContradiction fun hne => hw ⟨hmem, hne⟩
  filter_upwards [h₁, (continuous_snd.continuousAt (x := p)).eventually h₂] with q hq hd
  rintro ⟨w, hw, hs⟩
  have e : q.2 = p.2 := hd (hw.symm ▸ w.property)
  have eq : w = u := Subtype.ext (hw.symm.trans (e.trans hu))
  subst w
  exact Prod.ext (hq hs) e

end Billiards.AnalyticObstruction
