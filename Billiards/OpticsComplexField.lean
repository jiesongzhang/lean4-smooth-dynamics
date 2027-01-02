module

public import Billiards.OpticsComplexEval
public import Billiards.OpticsHolomorphic

@[expose] public section

/-!
# Endpoint coordinates and joint holomorphy of the slope fields

The independent variables are the horizontal side coordinates x, the
two heights y and the cap radius. The norm of endpoint displacement
in chord coordinates is exactly max(‖x-centers‖,‖y‖).
-/

noncomputable section

open Metric Set
open scoped InnerProductSpace

namespace Billiards.Optics.CRow

def center : Point := (-1,1)

def bases (x y : Point) : Inputs := ((-x.1,1-y.1),(-x.2,-1-y.2))

theorem bases_dist (x y : Point) :
    ‖bases x y - initial‖ = max ‖x-center‖ ‖y‖ := by
  have he : bases x y - initial =
      ((-(x.1 - -1),-y.1),(-(x.2 - 1),-y.2)) := by
    ext <;> simp [bases,initial,diagonalChord] <;> ring
  rw [he]
  simp only [center, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, norm_neg]
  ac_rfl

theorem embed_norm (x : Pair) : ‖embed x‖ = ‖x‖ := by
  simp [embed, Prod.norm_def]

theorem embed_sub (x y : Pair) : embed (x-y) = embed x - embed y := by
  simp [embed]

theorem embed_centers : embed centers = center := by simp [embed,centers,center]

theorem embed_dist (x : Pair) : ‖embed x - center‖ = ‖x-centers‖ := by
  rw [← embed_centers, ← embed_sub, embed_norm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem proj_coord (f : Frame E) (x y : ℝ) : proj f (f.coord x y) = ((x:ℂ),(y:ℂ)) := by
  rw [Frame.coord, proj_add, proj_scale, proj_scale, proj_H, proj_V]
  simp

theorem bases_proj (f : Frame E) {x y : Pair} (h : box x y) :
    bases (embed x) (embed y) = chords (f.points x y h) := by
  change _ = (proj f (f.V - f.coord x.1 y.1),proj f (-f.V - f.coord x.2 y.2))
  rw [proj_sub, proj_sub, proj_neg, proj_V, proj_coord, proj_coord]
  simp [bases,embed]

def Scheme.field (s : Scheme) (ρ : ℂ) (x y : Point) : Point := s.eval (ρ,bases x y)

variable {ε L : ℝ} (H : Scope ε L) {ρ : ℂ} {x y : Point}

theorem in_region (hr : ‖ρ‖ < ε) (hx : ‖x-center‖ < ε) (hy : ‖y‖ < ε) :
    (ρ,bases x y) ∈ region ε := by
  refine ⟨hr,?_⟩
  change ‖bases x y - initial‖ < ε
  rw [bases_dist]
  exact max_lt hx hy

include H in
theorem Scope.field_hol (s : Scheme) (hr : ‖ρ‖ < ε) (hx : ‖x-center‖ < ε) (hy : ‖y‖ < ε) :
    DifferentiableAt ℂ (Function.uncurry (s.field ρ)) (x,y) := by
  have he : DifferentiableAt ℂ (fun z : Inputs => (ρ,bases z.1 z.2)) (x,y) := by
    unfold bases
    fun_prop
  exact (H.eval_hol s (in_region hr hx hy)).comp (x,y) he

include H in
theorem Scope.field_bound (s : Scheme) (hr : ‖ρ‖ < ε) (hx : ‖x-center‖ < ε) (hy : ‖y‖ < ε) :
    ‖s.field ρ x y‖ ≤ L :=
  H.eval_bound s (in_region hr hx hy)

include H in
theorem Scope.field_decay (hr : ‖ρ‖ < ε) (hx : ‖x-center‖ < ε) (hy : ‖y‖ < ε)
    {d : ℕ} (hd : d%2 = 1) :
    ‖(Scheme.finite d).field ρ x y - Scheme.limit.field ρ x y‖ ≤ L * err d :=
  H.eval_decay (in_region hr hx hy) hd

variable [CompleteSpace E] {f : Frame E} (h : Planar f)
    {r : ℝ} (hr : |r| ≤ (1:ℝ)/1024) (hr' : |r| < ε)
    {u v : Pair} (hb : box u v) (hu : ‖u-centers‖ < ε) (hv : ‖v‖ < ε)

omit [CompleteSpace E] in
theorem in_embed_region (f : Frame E) (hbox : box u v)
    (h₀ : |r| < ε) (h₁ : ‖u-centers‖ < ε) (h₂ : ‖v‖ < ε) :
    ((r:ℂ),chords (f.points u v hbox)) ∈ region ε := by
  rw [← bases_proj]
  exact in_region (by simpa using h₀) (by rw [embed_dist]; exact h₁)
    (by rw [embed_norm]; exact h₂)

include h H hr' hb hu hv in
theorem Planar.finite_field_eq (d : ℕ) :
    (Scheme.finite d).field (r:ℂ) (embed u) (embed v) = embed (f.finiteField hr d u v) := by
  rw [Scheme.field,bases_proj f hb,Frame.finiteField,f.field_in _ hb]
  exact h.eval_finite H hr _ (in_embed_region f hb hr' hu hv) d

include h H hr' hb hu hv in
theorem Planar.ref_field_eq :
    Scheme.limit.field (r:ℂ) (embed u) (embed v) = embed (f.refField hr u v) := by
  rw [Scheme.field,bases_proj f hb,Frame.refField,f.field_in _ hb]
  exact h.eval_limit H hr _ (in_embed_region f hb hr' hu hv)

end Billiards.Optics.CRow
