module

public import Billiards.BoundaryNames
public import Billiards.OpticsGevreyOval
public import Billiards.OpticsGevreyRouting
public import Billiards.WallSamples

@[expose] public section

noncomputable section

/-! # Computing every derivative of the closed curve from three local arcs -/

namespace Billiards.Optics.Gevrey.Seal
open Effective Entropy Rounding Polar Set

structure WallData (W : Wall) : Prop where
  jets : Global W.g
  values : Sampled W.g
  growth : ∀ x, |deriv W.g x| ≤ 1+|x|

theorem wall_data {J : Collar} {g : ℝ → ℝ} (h : Arc J g) (hg : Jets {x | |x| ≤ J.b} g)
    (hj : CollarNames J) (ha : ArcNames J g) : WallData (wall h) :=
  ⟨wall_global h hg,sample_wall h hg hj ha,wall_growth h⟩

theorem WallData.evaluate {W : Wall} (h : WallData W) {I : Type} [Primcodable I]
    {a : I → ℝ} (ha : Names a) : Names (fun i ↦ W.g (a i)) :=
  h.values.at_names W.smooth h.growth ha

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Frame E} {L R C : Wall}

theorem sample_field (f : Frame E) (hl : WallData L) (hr : WallData R) (hc : WallData C) :
    PolarSamples f (field f L R C) := by
  have hb : Names (fun z : Number × Number ↦ real z.2) := Names.dyadic Computable.snd
  have hx := hb.multiply (samples_cos.reindex Computable.fst)
  have hy := hb.multiply (samples_sin.reindex Computable.fst)
  unfold PolarSamples field
  simp_rw [x_eq,y_eq]
  exact merge_names ((hl.evaluate hy).sub hx).exponential ((hr.evaluate hy).add hx).exponential
    ((hc.evaluate hx).sub hy).exponential ((hc.evaluate hx).add hy).exponential

set_option maxHeartbeats 700000 in
theorem effective_closure [ProperSpace E] (full : Full f)
    (hl : WallData L) (hr : WallData R) (hc : WallData C) :
    let F := field f L R C
    let hf : Positive F := field_positive full L R C
    let O := hf.oval (hf.compact (bounded full L R C)) (origin L R C f)
    ∃ γ : ℝ → E, Parametrizes O γ ∧ NamedCurve f γ ∧
      Global (X f ∘ γ) ∧ Global (Y f ∘ γ) := by
  intro F hf O
  have h₀ : F 0 < 1 := origin L R C f
  have hk : IsCompact (domain F) := hf.compact (bounded full L R C)
  obtain ⟨r,hp,hd,hper,he⟩ := radius f hf h₀ hk
  have hg := radius_global hf h₀ hl.jets hr.jets hc.jets hp hd he
  have hx : Global (X f ∘ curve f r) := by
    rw [show X f ∘ curve f r = fun t ↦ r t * Real.cos t from funext fun _ ↦ x_eq f _ _]
    exact fun S hs ↦ (hg S hs).mul (cos_global S hs)
  have hy : Global (Y f ∘ curve f r) := by
    rw [show Y f ∘ curve f r = fun t ↦ r t * Real.sin t from funext fun _ ↦ y_eq f _ _]
    exact fun S hs ↦ (hg S hs).mul (sin_global S hs)
  have ht : Function.Periodic (curve f r) (2*Real.pi) := by
    intro t
    rw [curve,curve,hper t,periodic_direction f t]
  have hn := named_curve hf h₀ hk (sample_field f hl hr hc) hp he ht hx hy
  refine ⟨curve f r,⟨hd.smul (smooth_direction f),ht,regular f r hp hd,
    fun _ _ ↦ simple f r hp,?_⟩,hn,hx,hy⟩
  ext p
  change p ∈ range (curve f r) ↔ p ∈ frontier (domain F)
  constructor
  · rintro ⟨t,rfl⟩
    exact hf.frontier_mem h₀ (he t)
  intro hx'
  have h₁ := hf.boundary hx'
  have hne : p ≠ 0 := fun e ↦ h₀.ne (e ▸ h₁)
  have hu := norm_pos_iff.mpr hne
  obtain ⟨t,ht'⟩ := onto full (norm_dir hu)
  have hh : ‖p‖ • direction f t = p := by rw [ht',rescale_dir]
  have hq := radial_unique hf h₀ (hp t)
    (show F (r t • direction f t) = 1 from he t) hu (by rw [hh,h₁])
  exact ⟨t,by rw [curve,← hq,hh]⟩

end Billiards.Optics.Gevrey.Seal

/-! # Effective closure requires optical data only at the two side arcs -/

namespace Billiards.Effective

variable {I : Type} [Primcodable I] {u : I → ℝ}

theorem Names.positive_root (h : Names u) (hp : ∀ i, 0 < u i) :
    Names (fun i ↦ Real.sqrt (u i)) := by
  have ht : Names (fun z : I × Number ↦ real z.2) := Names.dyadic Computable.snd
  have hu := (ht.multiply ht).quotient (h.reindex Computable.fst) (fun z ↦ hp z.1)
  refine crossing (fun i ↦ Real.sqrt_pos.mpr (hp i)) (fun i t ↦ t*t/u i) ?_ ?_ hu
  · intro i t ht₀
    rw [div_lt_iff₀ (hp i),one_mul,← sq]
    constructor <;> intro hh <;> nlinarith [Real.sq_sqrt (hp i).le,Real.sqrt_pos.mpr (hp i)]
  · intro i t ht₀
    rw [lt_div_iff₀ (hp i),one_mul,← sq]
    constructor <;> intro hh <;> nlinarith [Real.sq_sqrt (hp i).le,Real.sqrt_pos.mpr (hp i)]

end Billiards.Effective

namespace Billiards.Optics.Gevrey.Seal
open Effective Rounding

variable {ρ δ : ℝ}

theorem collar_names (hδ : 0 < δ) (hd : Names (fun _ : Number ↦ δ)) :
    CollarNames (collar hδ) := by
  have h₂ : Names (fun _ : Number ↦ (2:ℝ)) := by simpa using (Names.natural (X := Number) 2)
  exact ⟨hd,h₂.multiply hd⟩

theorem cap_wall_data (hr : 0 < ρ) (hs : ρ ≤ 1/1024) (hn : Names (fun _ : Number ↦ ρ)) :
    WallData (wall (cap_arc hr hs)) := by
  have h₂ : Names (fun _ : Number ↦ (2:ℝ)) := by simpa using (Names.natural (X := Number) 2)
  have h₈ : Names (fun _ : Number ↦ (8:ℝ)) := by simpa using (Names.natural (X := Number) 8)
  have h₁₅ : Names (fun _ : Number ↦ (15:ℝ)) := by simpa using (Names.natural (X := Number) 15)
  have hj : CollarNames (capCollar hr) := ⟨hn.quotient h₂ (fun _ ↦ by norm_num),
    (h₈.multiply hn).quotient h₁₅ (fun _ ↦ by norm_num)⟩
  refine wall_data _ (cap_jets hr) hj ⟨?_,?_⟩
  · rw [show cap ρ 0 = -1-ρ by simp [cap,Real.sqrt_sq hr.le]]
    exact Names.one.neg.sub hn
  intro t ht hb
  have hp (i : Number) : 0 < ρ^2-(t i)^2 := by
    have hl : |t i| ≤ 8*ρ/15 := hb i
    have hl' := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs] at hl'
    nlinarith [sq_pos_of_pos hr]
  have hu : Names (fun i ↦ ρ^2-(t i)^2) := by
    simpa only [sq] using (hn.multiply hn).sub (ht.multiply ht)
  have he : (fun i ↦ deriv (cap ρ) (t i)) =
      fun i ↦ t i / Real.sqrt (ρ^2-(t i)^2) := funext fun i ↦ (cap_deriv (hp i)).deriv
  rw [he]
  exact ht.quotient (hu.positive_root hp) (fun i ↦ Real.sqrt_pos.mpr (hp i))

end Billiards.Optics.Gevrey.Seal

/-!
## The local numerical hypotheses at the two side arcs

No numerical names for the cap arcs, extended graphs, implicit radius,
Gevrey constants or derivatives are additional inputs to this theorem.
-/

namespace Billiards.Optics.Gevrey.Seal
open Effective Rounding Polar Entropy Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {f : Frame E} {ρ δ : ℝ} {A B : ℝ → ℝ}

theorem LocalValues.add_smooth {J : Collar} (h : LocalValues J A) (k : SmoothName B) :
    LocalValues J (A+B) := fun t ht hb ↦ (h t ht hb).add (k.apply ht)

theorem LocalValues.neg {J : Collar} (h : LocalValues J A) :
    LocalValues J (-A) := fun t ht hb ↦ (h t ht hb).neg

set_option maxHeartbeats 600000 in
theorem effective_install (plane : Full f) (hr : 0 < ρ) (hs : |ρ| ≤ 1/1024)
    {hδ : 0 < δ} (hδ' : δ ≤ 1/64)
    (p : Prepared hδ A B) (hA : OnStrip δ A) (hB : OnStrip δ B)
    (nr : Names (fun _ : Number ↦ ρ)) (nd : Names (fun _ : Number ↦ δ))
    (na : LocalValues (collar hδ) A) (nb : LocalValues (collar hδ) B) :
    ∃ (O : Oval E) (γ : ℝ → E), RegularOval O ∧ Parametrizes O γ ∧
      NamedCurve f γ ∧ Global (X f ∘ γ) ∧ Global (Y f ∘ γ) ∧ Installed (p.sides f hs) O := by
  have hu := (le_abs_self ρ).trans hs
  have hj := collar_names hδ nd
  have hl := wall_data p.left hA.jets hj (na.arc_names hj hA.jets)
  have hv := wall_data p.right hB.jets.neg hj (nb.neg.arc_names hj hB.jets.neg)
  have hw := cap_wall_data hr hu nr
  let L := wall p.left
  let R := wall p.right
  let C := wall (cap_arc hr hu)
  let F := field f L R C
  have hf : Positive F := field_positive plane L R C
  have hc : IsCompact (domain F) := hf.compact (bounded plane L R C)
  have h₀ : F 0 < 1 := origin L R C f
  let O := hf.oval hc h₀
  obtain ⟨γ,hγ,hn,hxg,hyg⟩ := effective_closure plane hl hv hw
  have capH : O.Circular f.vertical ρ := by
    intro i u hu' hy
    exact hf.frontier_mem h₀ (cap_level L R plane hr hu i u hu' hy)
  refine ⟨O,γ,⟨F,hf,h₀,rfl,fun _ => ⟨hf.boundary,hf.frontier_mem h₀⟩,
    fun _ h => hf.regular h₀ (hf.boundary h),fun _ _ => rfl⟩,hγ,hn,hxg,hyg,?_⟩
  apply Installed.of_graphs (L := A) (R := B) (S := p.sides f hs) plane hr capH (fun _ _ => rfl) (fun _ _ => rfl)
  · intro y hy
    have hy' : |y| ≤ δ := (abs_lt.mpr hy).le
    have hx := abs_le.mp (show |A y+1| ≤ 1/64 by linarith [p.nearL y hy,abs_nonneg y])
    apply hf.frontier_mem h₀
    apply side_contact
    · rw [X,f.coord_h,abs_le]
      constructor <;> linarith [hx.1,hx.2]
    · rw [Y,f.coord_v]
      linarith
    · left
      rw [X,Y,f.coord_h,f.coord_v]
      exact (exact_on p.left hy').symm
  · intro y hy
    have hy' : |y| ≤ δ := (abs_lt.mpr hy).le
    have hx := abs_le.mp (show |B y-1| ≤ 1/64 by linarith [p.nearR y hy,abs_nonneg y])
    apply hf.frontier_mem h₀
    apply side_contact
    · rw [X,f.coord_h,abs_le]
      constructor <;> linarith [hx.1,hx.2]
    · rw [Y,f.coord_v]
      linarith
    · right
      rw [X,Y,f.coord_h,f.coord_v]
      change B y = -extendGraph (collar hδ) (-B) y
      rw [exact_on p.right hy',Pi.neg_apply,neg_neg]

end Billiards.Optics.Gevrey.Seal
