module

public import Billiards.OpticsGevreyPatch
public import Billiards.OpticsTheorem

@[expose] public section

/-!
# Deep optical branches

The same circular scattering problem is solved at the larger depths.
The global insertion uses a uniform disk constant fixed before choosing
the depth, ensuring arbitrary smallness of the first three seminorms.
-/

noncomputable section

open Set Filter Topology

namespace Billiards.Optics.Gevrey

open CRow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Frame E} {ρ : ℝ} {hr : |ρ| ≤ (1:ℝ)/1024} {A B : ℝ → ℝ}
    {ε L δ : ℝ} {ι : Type}

def last (M l : ℕ) := 2*(M+depth l)-1

theorem count (M l : ℕ) : last M l + 1 = 2*(M+2^(l^2)) := by
  have h : 0 < (2:ℕ)^(l^2) := by positivity
  unfold last depth
  omega

theorem odd (M l : ℕ) : last M l % 2 = 1 := by
  have h := count M l
  omega

def Branches (f : Frame E) (ρ : ℝ) (A B : ℝ → ℝ) (K : ℝ)
    (W : Coding.Matching ι) (l : ι → ℕ) (M : ℕ) : Prop :=
  ∃ F G : ι → ℂ → ℂ,
    Disks W.src F (4*K) M l ∧ Disks W.dst G (4*K) M l ∧
    ∀ i, ∃ v : Window,
      v.a = ((W.src i).left,(W.dst i).left) ∧
      v.b = ((W.src i).width,(W.dst i).width) ∧
      f.Beam ρ (last M (l i)) v
        (fun y => A y + Gluing.errorAt (W.src i) (F i) y)
        (fun z => B z + Gluing.errorAt (W.dst i) (G i) z)

theorem branches (h : Planar f) (H : Scope ε L)
    (ha : f.Reference hr A B) (hs : |ρ| < ε) (hδ : 2*δ ≤ size ε L)
    (W : Coding.Matching ι)
    (hw : ∀ i, (W.src i).enlarged ⊆ Ioo (-δ) δ ∧ (W.dst i).enlarged ⊆ Ioo (-δ) δ)
    (l : ι → ℕ) (M : ℕ) :
    Branches f ρ A B (constant ε L) W l M := by
  have hu (i : ι) := sizes hδ (hw i).1 (hw i).2
  have ht : size ε L ≤ (1:ℝ)/4096 := min_le_left _ _
  let I : ι → SmallBeams := fun i =>
    ⟨((W.src i).left,(W.dst i).left), ((W.src i).width,(W.dst i).width),
      (hu i).1.trans ht,(hu i).2.trans ht,(W.src i).pos,(W.dst i).pos⟩
  have hf (i : ι) := H.fits ha (I i) (hu i).1 (hu i).2
  choose F G hdisk hbeam using fun i => h.beam_disks hr H ha hs (I i) (hf i) (odd M (l i))
  have hk : 0 < constant ε L := by linarith [H.one_le]
  have hx (i : ι) : 2*constant ε L*((W.src i).width+(W.dst i).width) ≤ (1:ℝ)/2 := by
    have ht' : constant ε L * ((W.src i).width+(W.dst i).width) ≤ ε/32 :=
      (hf i).width
    linarith [H.small]
  have he (i : ι) (z : ℂ) (hz : ‖z‖ < 2) := (hdisk i).bound hk.le
    (W.src i).pos (W.dst i).pos (by positivity) (hx i) hz
  refine ⟨F,G,⟨by positivity,fun i => (hdisk i).left_hol,?_⟩,
    ⟨by positivity,fun i => (hdisk i).right_hol,?_⟩,?_⟩
  · intro i z hz
    have hh := (he i z hz).1
    rw [count] at hh
    exact hh.trans_eq (by simp only [depth,I]; ring)
  · intro i z hz
    have hh := (he i z hz).2
    rw [count] at hh
    exact hh.trans_eq (by simp only [depth,I]; ring)
  · intro i
    exact ⟨ha.window (I i),rfl,rfl,hbeam i⟩

end Billiards.Optics.Gevrey
