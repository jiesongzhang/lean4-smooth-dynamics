module

public import Mathlib

/-!
# The scalar implicit function lemma for polar coordinates

An everywhere positive root of a smooth equation varies smoothly if the
root on the positive half-line is unique and the radial derivative does
not vanish. No prior continuity of the selected root is required.
-/

@[expose] public section
noncomputable section
namespace Billiards.Polar
open Filter
open scoped Topology ContDiff ENat

def chart (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := (z.1,F z)

variable {F : ℝ × ℝ → ℝ} {z : ℝ × ℝ}

theorem radial_fderiv (h : ContDiff ℝ ∞ F) (z : ℝ × ℝ) :
    fderiv ℝ F z (0,1) = deriv (fun r ↦ F (z.1,r)) z.2 := by
  have hd : HasDerivAt (fun r ↦ (z.1,r)) ((0,1) : ℝ × ℝ) z.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  exact (((h.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt _ hd).deriv).symm

theorem regular_chart (h : ContDiff ℝ ∞ F)
    (hn : deriv (fun r ↦ F (z.1,r)) z.2 ≠ 0) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), HasFDerivAt (chart F) (L : _ →L[ℝ] _) z := by
  let A := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ F z)
  have hd : HasFDerivAt (chart F) A z :=
    (hasFDerivAt_fst).prodMk (h.differentiable (by simp) z).hasFDerivAt
  have inj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a,b⟩ he
    have ha : a = 0 := congrArg Prod.fst he
    subst a
    have hb : fderiv ℝ F z (0,b) = 0 := congrArg Prod.snd he
    rw [show ((0,b) : ℝ × ℝ) = b • ((0,1) : ℝ × ℝ) by simp,
      map_smul,smul_eq_mul,radial_fderiv h] at hb
    rw [(mul_eq_zero.mp hb).resolve_right hn]
    rfl
  let L := LinearEquiv.ofBijective A.toLinearMap
    ⟨inj,(LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp inj⟩
  exact ⟨L.toContinuousLinearEquiv,hd⟩

theorem smooth_root (h : ContDiff ℝ ∞ F) (r : ℝ → ℝ) (hp : ∀ t, 0 < r t)
    (he : ∀ t, F (t,r t) = 1)
    (hu : ∀ t s, 0 < s → F (t,s) = 1 → s = r t)
    (hn : ∀ t, deriv (fun s ↦ F (t,s)) (r t) ≠ 0) : ContDiff ℝ ∞ r := by
  rw [contDiff_iff_contDiffAt]
  intro t
  let z := (t,r t)
  have hc : ContDiffAt ℝ ∞ (chart F) z := (contDiff_fst.prodMk h).contDiffAt
  obtain ⟨L,hd⟩ := regular_chart h (z := z) (hn t)
  have hz : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let φ := hc.toOpenPartialHomeomorph (chart F) (f' := L) hd hz
  let G := hc.localInverse (f' := L) hd hz
  have ht : ContDiffAt ℝ ∞ G (t,1) := by
    have hh := hc.to_localInverse (f' := L) hd hz
    rw [show chart F z = (t,1) from Prod.ext rfl (he t)] at hh
    exact hh
  have hs : G (t,1) = z := by
    rw [← show chart F z = (t,1) from Prod.ext rfl (he t)]
    exact hc.localInverse_apply_image (f' := L) hd hz
  have hi : (t,(1:ℝ)) ∈ φ.target := by
    rw [← show chart F z = (t,1) from Prod.ext rfl (he t)]
    exact hc.image_mem_toOpenPartialHomeomorph_target (f' := L) hd hz
  have hm : ContDiffAt ℝ ∞ (fun u : ℝ ↦ (u,(1:ℝ))) t :=
    contDiffAt_id.prodMk contDiffAt_const
  have ho : ContDiffAt ℝ ∞ (fun u ↦ (G (u,1)).2) t := (ht.comp t hm).snd
  apply ho.congr_of_eventuallyEq
  have ha : 0 < (G (t,1)).2 := by rw [hs]; exact hp t
  filter_upwards [hm.continuousAt.eventually (φ.open_target.mem_nhds hi),
    ho.continuousAt.eventually (lt_mem_nhds ha)] with u h₁ h₂
  have e : chart F (G (u,1)) = (u,1) := φ.right_inv h₁
  have e₁ : (G (u,1)).1 = u := congrArg Prod.fst e
  have e₂ : F (G (u,1)) = 1 := congrArg Prod.snd e
  exact (hu u _ h₂ (by exact (congrArg F (show (u,(G (u,1)).2) = G (u,1) from Prod.ext e₁.symm rfl)).trans e₂)).symm

end Billiards.Polar
