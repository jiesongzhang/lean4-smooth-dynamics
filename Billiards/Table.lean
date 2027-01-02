module

public import Billiards.Perturbation
public import Billiards.Completion
public import Billiards.EntropyMatching

/-!
# A single smooth strictly convex table for an entire transition rule

The paired optical solutions are local. Their normalized errors are
inserted in two extended side graphs before rounding. This produces one
domain for all addresses, with unchanged optical data up to both endpoints
of every beam. The depth does not depend on the launched configuration.
-/

@[expose] public section
noncomputable section
namespace Billiards.Rounding
open Set Optics Entropy Gluing Coding Restart Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  {f : Frame E} {ρ δ : ℝ} {A B U V : ℝ → ℝ} {hδ : 0 < δ}

def Prepared.sides (p : Prepared hδ A B) (f : Frame E) (hs : |ρ| ≤ 1/1024) :
    SideCurves f δ :=
  SideCurves.ofGraphs f hδ hs (arc_regular p.left)
    (by simpa only [Pi.neg_apply,neg_neg] using (arc_regular p.right).neg) p.nearL p.nearR

theorem Prepared.installed (p : Prepared hδ A B) (plane : Full f)
    (hr : 0 < ρ) (hs : |ρ| ≤ 1/1024) (ht : δ ≤ 1/64) :
    ∃ O : Oval E, RegularOval O ∧ Installed (p.sides f hs) O := by
  obtain ⟨O,ho,hc,hl,hr'⟩ := complete plane hr (le_trans (le_abs_self _) hs)
    hδ ht p.left p.right p.nearL p.nearR
  refine ⟨O,ho,?_⟩
  exact Installed.of_graphs plane hr hc (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hl hr'

variable {ι : Type} {W : Matching ι} {M : ℕ} {F G : ι → ℂ → ℂ}

omit [ProperSpace E] in
theorem Prepared.routing (h : Prepared hδ (A+U) (B+V)) (hs : |ρ| ≤ 1/1024)
    (paths : ∀ i, ∃ v : Window,
      v.a = ((W.src i).left,(W.dst i).left) ∧ v.b = ((W.src i).width,(W.dst i).width) ∧
      f.Beam ρ (depth W M i) v
        (fun y ↦ A y + errorAt (W.src i) (F i) y)
        (fun y ↦ B y + errorAt (W.dst i) (G i) y))
    (left : ∀ i x, x ∈ (W.src i).body → U =ᶠ[𝓝 x] errorAt (W.src i) (F i))
    (right : ∀ i x, x ∈ (W.dst i).body → V =ᶠ[𝓝 x] errorAt (W.dst i) (G i)) :
    ServedMatching (h.sides f hs) W (depth W M) := by
  intro i t ht
  obtain ⟨v,ha,hb,hp⟩ := paths i
  have ht' : t ∈ Ioo (-2:ℝ) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine Served.of_beam hp ht' ?_ ?_ ?_ ?_
  · rw [ha,hb]; rfl
  · rw [ha,hb]; rfl
  · filter_upwards [left i _ (Coding.Beam.point_mem _ ht)] with y hy
    change f.coord (A y + U y) y = _
    rw [hy]
  · filter_upwards [right i _ (Coding.Beam.point_mem _ ht)] with y hy
    change f.coord (B y + V y) y = _
    rw [hy]

variable {Q Γ : Type} {blank : Γ}

theorem construct (plane : Full f) (hr : 0 < ρ) (hs : |ρ| ≤ 1/1024)
    (hδ : 0 < δ) (ht : δ ≤ 1/1024) (P : Parameters Γ Q blank δ) (T : Table Q Γ)
    {K : ℝ} (ref : ReferenceArcs A B δ)
    (supply : ∀ M : ℕ, 1 ≤ M → Branches f ρ A B K (P.beams T) (level P T) M) :
    ∃ (O : Oval E) (S : BeamChain T δ blank f),
      S.P = P ∧ S.sides.radius = ρ ∧ 1 ≤ S.M ∧ RegularOval O ∧
      Installed S.sides O ∧ S.Routing := by
  obtain ⟨M,hm,hM⟩ := smooth_insertion P T hδ K (by norm_num : (0:ℝ) < 1/1024) 1
  obtain ⟨F,G,hfg,paths⟩ := supply M hm
  obtain ⟨U,V,hu,hv,small,left,right⟩ := hM F G hfg
  have h := prepare hδ ht ref hu hv small
  obtain ⟨O,ho,hi⟩ := h.installed plane hr hs (by linarith)
  let S : BeamChain T δ blank f := ⟨P,M,h.sides f hs⟩
  refine ⟨O,S,rfl,rfl,hm,ho,hi,?_⟩
  apply Prepared.routing (W := P.beams T) (M := M) h hs _ left right
  intro i
  obtain ⟨v,ha,hb,hp⟩ := paths i
  refine ⟨v,ha,hb,?_⟩
  have hd : depth (P.beams T) M i = 2*(M+(level P T i)^2)-1 := by
    unfold depth reflections level
    omega
  rw [hd]
  exact hp

theorem all_rules (plane : Full f) (hr : 0 < ρ) (hs : |ρ| ≤ 1/1024) (H : Supply f ρ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ τ →
      ∀ {Q Γ : Type} {blank : Γ} (P : Parameters Γ Q blank δ) (T : Table Q Γ),
      ∃ (O : Oval E) (S : BeamChain T δ blank f),
        S.P = P ∧ S.sides.radius = ρ ∧ 1 ≤ S.M ∧ RegularOval O ∧
        Installed S.sides O ∧ S.Routing := by
  obtain ⟨A,B,K,τ,_,hτ,h⟩ := H
  refine ⟨min τ (1/1024),lt_min hτ (by norm_num),?_⟩
  intro δ hδ ht Q Γ blank P T
  obtain ⟨ref,local_sol⟩ := h δ hδ ((le_min_iff.mp ht).1)
  exact construct plane hr hs hδ ((le_min_iff.mp ht).2) P T ref
    (local_sol (P.beams T) (P.beams_fit T) (level P T))

end Billiards.Rounding
