module

public import Billiards.OpticsComplexChain

@[expose] public section

/-!
# Compatibility of the complex and Euclidean normal chains

Every Euclidean solution embeds into the complex ball of radius two.
Hence uniqueness identifies all the real restrictions without a choice
of analytic continuation along the real axis.
-/

noncomputable section

open scoped InnerProductSpace

namespace Billiards.Optics.CRow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {ρ : ℝ}

theorem proj_neg (f : Frame E) (x : E) : proj f (-x) = -proj f x := by
  ext <;> simp [proj, inner_neg_left]

theorem proj_sub (f : Frame E) (x y : E) : proj f (x-y) = proj f x - proj f y := by
  rw [sub_eq_add_neg, proj_add, proj_neg, sub_eq_add_neg]

@[simp] theorem proj_zero (f : Frame E) : proj f 0 = 0 := by
  ext <;> simp [proj]

theorem proj_pick (f : Frame E) (x : E) (b : Bool) :
    proj f (pick b x) = pick b (proj f x) := by cases b <;> simp [pick]

theorem Planar.dir_proj (h : Planar f) (x : E) : direction (proj f x) = proj f (dir x) := by
  by_cases hx : x = 0
  · simp [hx,dir,direction]
  · exact h.normalize (norm_pos_iff.mpr hx)

theorem proj_chord (f : Frame E) (a x y : E) (ρ : ℝ) :
    proj f (chord ρ a x y) = proj f a + (ρ:ℂ) • (proj f x - proj f y) := by
  rw [chord,proj_add,proj_scale,proj_sub]

theorem Planar.project_step (h : Planar f) (D : Row E) (ρ : ℝ) (x y z : E) :
    step (ρ:ℂ) (projectRow f D) (proj f x) (proj f y) (proj f z) =
      proj f (D.update ρ x y z) := by
  change direction (direction (proj f D.a + (ρ:ℂ) • (proj f x - proj f y)) +
    direction (proj f D.b + (ρ:ℂ) • (proj f x - proj f z))) = _
  rw [← proj_chord, ← proj_chord, h.dir_proj, h.dir_proj, ← proj_add, h.dir_proj]
  rfl

def projectPlan (f : Frame E) (S : ℤ → Site E) : Plan :=
  fun i => ⟨projectRow f (S i).row, (S i).usePrev, (S i).useNext⟩

theorem Planar.project_solution (h : Planar f) {S : ℤ → Site E} {X : ℤ → E}
    (hX : Optics.Solves S ρ X) :
    Solves (projectPlan f S) (ρ:ℂ) (fun i => proj f (X i)) := by
  refine ⟨fun i => (proj_bound f _).trans ((hX.bound i).trans (by norm_num)), ?_⟩
  intro i
  change proj f (X i) = step _ (projectRow f (S i).row) (proj f (X i))
    (pick (S i).usePrev (proj f (X (i-1)))) (pick (S i).useNext (proj f (X (i+1))))
  rw [← proj_pick, ← proj_pick, h.project_step]
  exact congrArg (proj f) (hX i)

variable [CompleteSpace E]

theorem Planar.normals_eq (h : Planar f) {S : ℤ → Site E} {T : Plan}
    (hr : |ρ| ≤ (1:ℝ)/1024) (ht : T = projectPlan f S)
    (hv : Valid T (ρ:ℂ)) (i : ℤ) :
    normals T (ρ:ℂ) i = proj f (Optics.normals S hr i) := by
  subst T
  exact congrFun ((normals_solve hv).unique
    (h.project_solution (Optics.normals_solve S hr)) hv) i

end Billiards.Optics.CRow
