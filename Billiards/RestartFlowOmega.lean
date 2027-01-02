module

public import Billiards.RestartFlowMiddle
public import Billiards.RestartEscape

/-!
# A common vertical orbit in every nonperiodic coded omega-limit set

Late configurations have arbitrarily long blocks. The middle of such a
block shadows any prescribed point on either oriented diameter flight.
The omega-limit condition means membership in the closure of every
forward tail of the orbit.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy.BeamChain

open Billiards.Flow Billiards.Coding Billiards.Restart Billiards.Optics
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {δ : ℝ} {f : Frame E} {O : Oval E} {Q A : Type} {blank : A} {T : Table Q A}
  (S : BeamChain T δ blank f) (H : Installed S.sides O) (R : S.Routing)
  (c : Config Q A)
  (esc : ∀ N m : ℕ, ∃ l : ℕ, m ≤ l ∧ N < (T.step^[l] c).head.natAbs)
include H R esc

theorem late_visit {q : E × E} (hq : q ∈ Vertical f.vertical S.sides.radius)
    (B ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, B ≤ t ∧ dist (motion O t (aim f (S.heightAt c))) q < ε := by
  obtain ⟨j, hj, s, hs, rfl⟩ := hq
  have hs' : 0 < 1+s := by linarith [hs.1]
  have hδ : 0 < min ((diameterTime S.sides.radius-s)/2) (ε/(1+s)) :=
    lt_min (by linarith [hs.2]) (div_pos hε hs')
  obtain ⟨k, hk⟩ := (tail_tendsto.eventually (gt_mem_nhds hδ)).exists
  obtain ⟨ha, hb⟩ := lt_min_iff.mp hk
  have hsmall : (1+s)*tail k < ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ hs').mp hb
  obtain ⟨m, hm⟩ := exists_nat_gt B
  obtain ⟨l, hl, large⟩ := esc (4*k+12) m
  let d := T.step^[l] c
  have hlen : 4*k+12 ≤ S.length d := by
    apply le_trans _ (S.length_bound d).1
    unfold weight
    change 4*k+12 < d.head.natAbs at large
    nlinarith
  obtain ⟨u, p, hu, hp⟩ := S.central_visit H R d k j hj hlen s hs.1 (by linarith)
  obtain ⟨t, ht, ht'⟩ := S.reach_launch H R c l
  have hml : (m:ℝ) ≤ l := by exact_mod_cast hl
  refine ⟨t+u, by linarith [hu.nonneg], ?_⟩
  rw [(ht'.concat hu).value]
  exact hp.trans_lt hsmall

theorem vertical_limit {q : E × E} (hq : q ∈ Vertical f.vertical S.sides.radius) (B : ℝ) :
    project f q ∈ closure ((fun t => billiard O f t (launch (S.heightAt c))) '' Set.Ici B) := by
  have hc : Continuous (project f) := by unfold project X Y; fun_prop
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨η, hη, hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := q)) ε hε
  obtain ⟨t, ht, h⟩ := S.late_visit H R c esc hq B η hη
  refine ⟨billiard O f t (launch (S.heightAt c)), ⟨t, ht, rfl⟩, ?_⟩
  rw [dist_comm, billiard, embed_launch]
  exact hd h

omit esc in
theorem nonperiodic_omega [Finite Q] [Finite A]
    (hp : ¬ ∃ t : ℝ, 0 < t ∧
      billiard O f t (launch (S.heightAt c)) = launch (S.heightAt c))
    {q : E × E} (hq : q ∈ Vertical f.vertical S.sides.radius) :
    billiard O f (2*diameterTime S.sides.radius) (project f q) = project f q ∧
      ∀ B : ℝ, project f q ∈
        closure ((fun t => billiard O f t (launch (S.heightAt c))) '' Set.Ici B) := by
  have br : BeamReturn
      (matching S.P.alphabet S.P.label S.P.scale S.P.pos blank T)
      (Set.Ioo (-δ) δ) (billiard O f) := S.beamReturn H H.height_bound R
  have hnp := (not_congr (br.periodic c)).mp hp
  refine ⟨?_, S.vertical_limit H R c ((T.escape_iff_nonperiodic c).mpr hnp) hq⟩
  rw [billiard, H.plane.embed_project, vertical_periodic H.circular H.positive hq]

end Billiards.Entropy.BeamChain
