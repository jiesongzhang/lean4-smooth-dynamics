module

public import Billiards.OpticsComplexSlope
public import Billiards.OpticsReference

@[expose] public section

/-!
# Holomorphic extensions of the two physical slope fields

Both the finite and limiting pairs are defined on the same complex
product neighborhood. Restriction to the Euclidean plane gives the
actual slopes of the solved specular paths.
-/

noncomputable section

namespace Billiards.Optics.CRow

structure Scheme where
  first : Layout
  last : Layout
  index : ℤ

def Scheme.finite (d : ℕ) : Scheme := ⟨chain d,chain d,d⟩
def Scheme.limit : Scheme := ⟨left,right,0⟩

def Scheme.eval (s : Scheme) (z : ℂ × Inputs) : Point :=
  (response (incoming s.first 0 z), response (outgoing s.last s.index z))

variable {ε L : ℝ} (H : Scope ε L) {z : ℂ × Inputs}

include H in
theorem Scope.eval_hol (s : Scheme) (hz : z ∈ region ε) :
    DifferentiableAt ℂ s.eval z :=
  (H.in_hol _ _ hz).prodMk (H.out_hol _ _ hz)

include H in
theorem Scope.eval_bound (s : Scheme) (hz : z ∈ region ε) : ‖s.eval z‖ ≤ L := by
  rw [Scheme.eval,Prod.norm_def]
  exact max_le (H.bound _ (H.inside_in _ _ hz)) (H.bound _ (H.inside_out _ _ hz))

include H in
theorem Scope.eval_decay (hz : z ∈ region ε) {d : ℕ} (hd : d%2 = 1) :
    ‖(Scheme.finite d).eval z - Scheme.limit.eval z‖ ≤ L * err d := by
  have hs : ‖z.1‖ ≤ 1 := hz.1.le.trans H.small
  have hm (u v : Point) (h : ‖u-v‖ ≤ err d) :
      ‖z.1 • u - z.1 • v‖ ≤ err d := by
    rw [← smul_sub, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans h
  rw [Prod.norm_def]
  apply max_le
  · refine (H.lip _ _ (H.inside_in (chain d) 0 hz) (H.inside_in left 0 hz)).trans ?_
    apply mul_le_mul_of_nonneg_left _ H.lip_pos.le
    rw [incoming, incoming, add_sub_add_left_eq_sub]
    exact hm _ _ (H.radius.first hz d)
  · refine (H.lip _ _ (H.inside_out (chain d) d hz) (H.inside_out right 0 hz)).trans ?_
    apply mul_le_mul_of_nonneg_left _ H.lip_pos.le
    rw [outgoing, outgoing, neg_sub_neg, add_sub_add_left_eq_sub, norm_sub_rev]
    exact hm _ _ (H.radius.last hz hd)

def embed (p : Pair) : Point := ((p.1:ℂ),(p.2:ℂ))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} (h : Planar f)

include h in
theorem Planar.response_eq (x : E) : response (proj f x) = (f.slope (dir x) : ℂ) := by
  rw [response, h.dir_proj]
  simp [Frame.slope, proj]

include h in
theorem Planar.response_neg (x : E) : response (-proj f x) = (f.slope (-dir x) : ℂ) := by
  rw [← proj_neg, h.response_eq]
  simp [dir]

variable [CompleteSpace E] {ρ : ℝ} (hr : |ρ| ≤ (1:ℝ)/1024)
    (p : Frame.Ports f) (hp : ((ρ:ℂ),chords p) ∈ region ε)

include h H hp in
theorem Planar.eval_eq {s : Scheme} {S T : ℤ → Site E}
    (hs : plan s.first (chords p) = projectPlan f S)
    (ht : plan s.last (chords p) = projectPlan f T) :
    s.eval ((ρ:ℂ),chords p) =
      embed (f.slope (p.A.ray ρ (Optics.normals S hr 0)),
        f.slope (-p.B.ray ρ (Optics.normals T hr s.index))) := by
  have h₁ := h.normals_eq hr hs ((H.radius.family s.first).valid _ hp) 0
  have h₂ := h.normals_eq hr ht ((H.radius.family s.last).valid _ hp) s.index
  have hA : incoming s.first 0 ((ρ:ℂ),chords p) =
      proj f (chord ρ (f.V - p.A.pt) (Optics.normals S hr 0) 0) := by
    rw [proj_chord,proj_zero,sub_zero]
    exact congrArg (fun u => proj f (f.V - p.A.pt) + (ρ:ℂ) • u) h₁
  have hB : outgoing s.last s.index ((ρ:ℂ),chords p) =
      -proj f (chord ρ (-f.V - p.B.pt) (Optics.normals T hr s.index) 0) := by
    rw [proj_chord,proj_zero,sub_zero]
    exact congrArg (fun u => -(proj f (-f.V - p.B.pt) + (ρ:ℂ) • u)) h₂
  rw [Scheme.eval,hA,hB,h.response_eq,h.response_neg]
  rfl

include h H hp in
theorem Planar.eval_finite (d : ℕ) :
    (Scheme.finite d).eval ((ρ:ℂ),chords p) = embed (p.slopes hr d) :=
  h.eval_eq H hr p hp (s := .finite d) (proj_chain p d) (proj_chain p d)

include h H hp in
theorem Planar.eval_limit :
    Scheme.limit.eval ((ρ:ℂ),chords p) = embed (p.limits hr) :=
  h.eval_eq H hr p hp (s := .limit) (proj_left p) (proj_right p)

end Billiards.Optics.CRow
