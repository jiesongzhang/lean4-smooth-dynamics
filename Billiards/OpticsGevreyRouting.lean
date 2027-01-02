module

public import Billiards.OpticsGevreyInsertion
public import Billiards.OpticsGevreyStrip
public import Billiards.PhysicalTable
public import Billiards.Table

@[expose] public section

/-!
# The deeper schedule for a physical table

The two installed side graphs have simultaneous Gevrey bounds. We use
the smooth completion to obtain the actual billiard return. The side
estimates in this module concern the strip, not the connecting arcs.
-/

noncomputable section

open Set Filter Topology

namespace Billiards.Optics.Gevrey

open Coding Entropy Restart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {f : Frame E} {ρ : ℝ} {hr : |ρ| ≤ (1:ℝ)/1024} {A B : ℝ → ℝ}
    {ε L δ : ℝ} {ι : Type}

/-- Simultaneous solution of the reflection and regularity constraints. -/
theorem solve (h : CRow.Planar f) (H : CRow.Scope ε L) (ha : f.Reference hr A B)
    (hs : |ρ| < ε) (hk : CRow.constant ε L * |ρ| ≤ CRow.size ε L / 4096)
    (hδ : 0 < δ) (hu : δ ≤ CRow.size ε L / 8)
    (W : Matching ι)
    (hw : ∀ i, (W.src i).enlarged ⊆ Ioo (-δ) δ ∧ (W.dst i).enlarged ⊆ Ioo (-δ) δ)
    (l : ι → ℕ) (hl : Gluing.Placement W.src (-δ) δ l)
    (hr' : Gluing.Placement W.dst (-δ) δ l) (m : ℕ) :
    ∃ (M : ℕ) (u v : ℝ → ℝ) (p : Rounding.Prepared hδ u v),
      m ≤ M ∧ OnStrip δ u ∧ OnStrip δ v ∧
      ServedMatching (p.sides f hr) W (fun i => last M (l i)) := by
  have ht : CRow.size ε L ≤ (1:ℝ)/4096 := min_le_left _ _
  have ref := h.arcs H ha hs hk hu
  obtain ⟨hA,hB⟩ := sides h H ha hs hu
  obtain ⟨M,U,V,hM,hU,hV,hsmall,_,_,F,G,left,right,paths⟩ :=
    insert hl hr' (by linarith) (branches h H ha hs (by linarith) W hw l)
      m (by norm_num : (0:ℝ) < 1/1024)
  have p := Rounding.prepare hδ (by linarith) ref hU.smooth hV.smooth hsmall
  refine ⟨M,A+U,B+V,p,hM,hA.add hU,hB.add hV,?_⟩
  intro i t ht'
  obtain ⟨v,ha',hb',hp⟩ := paths i
  have ht'' : t ∈ Ioo (-2:ℝ) 2 := ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
  refine Served.of_beam hp ht'' ?_ ?_ ?_ ?_
  · rw [ha',hb']; rfl
  · rw [ha',hb']; rfl
  · filter_upwards [left i _ (Coding.Beam.point_mem _ ht')] with y hy
    change f.coord (A y + U y) y = _
    rw [hy]
  · filter_upwards [right i _ (Coding.Beam.point_mem _ ht')] with y hy
    change f.coord (B y + V y) y = _
    rw [hy]

variable {Q Γ : Type} {blank : Γ}

def SideBounds (S : SideCurves f δ) : Prop :=
  ∃ u v : ℝ → ℝ, OnStrip δ u ∧ OnStrip δ v ∧
    (∀ y, S.L y = f.coord (u y) y) ∧ (∀ y, S.R y = f.coord (v y) y)

/-- This is the exact intermediate collision count 2(M+2^(l²)). -/
theorem family (plane : Full f) (H : CRow.Scope ε L)
    (ha : f.Reference hr A B) (hρ : 0 < ρ) (hs : |ρ| < ε)
    (hk : CRow.constant ε L * |ρ| ≤ CRow.size ε L / 4096)
    (hδ : 0 < δ) (hu : δ ≤ CRow.size ε L / 8)
    (P : Parameters Γ Q blank δ) (T : Table Q Γ) (m : ℕ) :
    ∃ (M : ℕ) (O : Oval E) (S : SideCurves f δ) (F : Flow.Family O f δ (P.beams T)),
      m ≤ M ∧ Rounding.RegularOval O ∧ Installed S O ∧ SideBounds S ∧ S.radius = ρ ∧
      ∀ i, F.n i = 2*(M+2^((Gluing.level P T i)^2))+1 := by
  have ht : CRow.size ε L ≤ (1:ℝ)/4096 := min_le_left _ _
  obtain ⟨hl,hr'⟩ := Gluing.placements P T hδ
  obtain ⟨M,u,v,p,hM,hU,hV,served⟩ := solve (planar_of_full plane) H ha hs hk hδ hu
    (P.beams T) (P.beams_fit T) (Gluing.level P T) hl hr' m
  obtain ⟨O,ho,hi⟩ := p.installed plane hρ hr (by linarith)
  let F := hi.family (by linarith) (P.beams T) (fun i => last M (Gluing.level P T i))
    (fun i => odd _ _)
    (fun i _ hx => (P.beams_fit T i).1 (Coding.Beam.mem_enlarged _ (Coding.Beam.point_mem _ hx)))
    (fun i _ hx => (P.beams_fit T i).2 (Coding.Beam.mem_enlarged _ (Coding.Beam.point_mem _ hx)))
    served
  refine ⟨M,O,_,F,hM,ho,hi,⟨u,v,hU,hV,fun _ => rfl,fun _ => rfl⟩,rfl,?_⟩
  intro i
  change last M (Gluing.level P T i) + 1 + 1 = _
  rw [count]

end Billiards.Optics.Gevrey
