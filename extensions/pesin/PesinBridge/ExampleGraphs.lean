import PesinBridge.ExampleOscillation
import PesinBridge.ExampleSeparation
import PesinBridge.ExampleProjectiveSkew

/-!
# Two invariant graphs with identical vertical spectra and different oscillation

All distances in the fiber are taken in the standard affine chart. Both
sections have compact image there. The backward separation uses one fixed
partner per center and radius, simultaneously for every sufficiently fast rate.
-/

open Filter Topology Real Set
open InvariantGraphs.ExampleVertical InvariantGraphs.ExampleProjective

namespace InvariantGraphs.ExampleCat

noncomputable section

def cat : X ≃ₜ X := ⟨T,continuous_T,continuous_T_symm⟩

/-- The first axis is indexed by false, the second by true. -/
def axis (i : Bool) (s : ℝ) : V := if i then (0,s) else (s,0)

theorem continuous_axis (i : Bool) : Continuous (axis i) := by
  cases i
  · exact continuous_id.prodMk continuous_const
  · exact continuous_const.prodMk continuous_id

theorem dist_axis (i : Bool) (s t : ℝ) : dist (axis i s) (axis i t) = |s-t| := by
  cases i <;> simp [axis,Prod.dist_eq,Real.dist_eq,abs_nonneg]

def sectionMap (i : Bool) (c : ℝ) (x : X) : X × Plane := (x,embed (axis i (height c x)))

theorem continuous_section (i : Bool) {c : ℝ} (hc : 1 < c) :
    Continuous (sectionMap i c) :=
  continuous_id.prodMk (continuous_embed.comp ((continuous_axis i).comp (continuous_height hc)))

variable {a b : ℝ}

def system (ha : 1 < a) (hb : 1 < b) (i : Bool) : X × Plane ≃ₜ X × Plane :=
  skew ha hb cat ((continuous_axis i).comp continuous_ψ)

theorem invariant_section (ha : 1 < a) (hb : 1 < b) (i : Bool) (x : X) :
    system ha hb i (sectionMap i (if i then b else a) x) =
      sectionMap i (if i then b else a) (T x) := by
  unfold sectionMap system
  rw [skew_embed]
  cases i <;> simp [cat,axis,step,invariant_height ha,invariant_height hb]

/-- Product coordinates on the affine part of the bundle. -/
def chartPoint (z : X × Plane) := (z.1, coords z.2)

def graphOsc (g : X → X × Plane) (x : X) (r : ℝ) : ℝ :=
  ⨆ t : {t : ℝ // |t| < r}, dist (chartPoint (g (E t x))) (chartPoint (g x))

theorem graphOsc_eq (i : Bool) (c : ℝ) (x : X) :
    graphOsc (sectionMap i c) x = lineOsc c x := by
  funext r
  simp only [graphOsc, chartPoint, sectionMap, coords_embed, lineOsc]
  congr 1
  funext t
  rw [Prod.dist_eq,dist_axis]

def Separated (F : X × Plane ≃ₜ X × Plane) (g : X → X × Plane) (c : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ x, ∃ t, |t| < r ∧ ∀ s : ℝ, log c < s → ∀ C : ℝ,
    ∀ᶠ n : ℕ in atTop, C * exp (-s * n) <
      dist (chartPoint (F.symm^[n] (g (E t x)))) (chartPoint (F.symm^[n] (g x)))

theorem separated_of_invariant (i : Bool) {c : ℝ} (hc : 1 < c) (hl : c < lam)
    (F : X × Plane ≃ₜ X × Plane)
    (hF : ∀ x, F (sectionMap i c x) = sectionMap i c (T x)) :
    Separated F (sectionMap i c) c := by
  have hi (n : ℕ) (x : X) :
      F.symm^[n] (sectionMap i c x) = sectionMap i c (T.symm^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      apply F.injective
      rw [F.apply_symm_apply,hF,T.apply_symm_apply]
  intro r hr x
  obtain ⟨d,hd,h⟩ := scalar_backward_separation hc hl T_E (invariant_height hc)
    lip pi_pos.le (uniform_witness hc hl) r hr
  obtain ⟨t,ht,hsep⟩ := h x
  refine ⟨t,ht,fun s hs C => ?_⟩
  filter_upwards [scalar_no_fast (zero_lt_one.trans hc) hd hsep s hs C] with n hn
  rw [hi,hi,Prod.dist_eq]
  apply lt_max_of_lt_right
  simpa only [chartPoint,sectionMap,coords_embed,dist_axis] using
    (show C * exp (-s * n) < dist (axis i (height c (T.symm^[n] (E t x))))
      (axis i (height c (T.symm^[n] x))) by rw [dist_axis]; exact hn)

/-- The spectrum here is computed from the Fréchet derivatives of the actual
iterates in the affine chart. -/
structure GraphProperties (F : X × Plane ≃ₜ X × Plane) (g : X → X × Plane)
    (a b c : ℝ) : Prop where
  projection : ∀ z, (F z).1 = T z.1
  continuous : Continuous g
  right_inverse : ∀ x, (g x).1 = x
  compact_chart : ∃ K : Set V, IsCompact K ∧ ∀ x, (g x).2 ∈ embed '' K
  invariant : ∀ x, F (g x) = g (T x)
  vertical : ∀ x, fiberRates F x (coords (g x).2) = {log a, log b}
  separated : Separated F g c
  powers : ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ 1 →
      K * r ^ exponent c ≤ graphOsc g x r ∧ graphOsc g x r ≤ C * r ^ exponent c
  limit : ∀ x, Tendsto (fun r => log (graphOsc g x r) / log r) (𝓝[>] 0) (𝓝 (exponent c))

theorem graph_properties (ha : 1 < a) (hab : a < b) (hb : b < lam) (i : Bool) :
    GraphProperties (system ha (ha.trans hab) i) (sectionMap i (if i then b else a))
      a b (if i then b else a) := by
  let c := if i then b else a
  have hc : 1 < c := by cases i; exact ha; exact ha.trans hab
  have hl : c < lam := by cases i; exact hab.trans hb; exact hb
  have hi := invariant_section ha (ha.trans hab) i
  refine ⟨fun _ => rfl,continuous_section i hc,fun _ => rfl,?_,hi,?_,
    separated_of_invariant i hc hl _ hi,?_,?_⟩
  · exact ⟨_, isCompact_range ((continuous_axis i).comp (continuous_height hc)),
      fun x => ⟨_,mem_range_self x,rfl⟩⟩
  · exact fun x => skew_rates ha hab cat ((continuous_axis i).comp continuous_ψ) x _
  · simp only [graphOsc_eq]
    exact lineOsc_bounds hc hl
  · simp only [graphOsc_eq]
    exact lineOsc_limit hc hl

/-- The pair from §6 for the symmetric cat map and the first Fourier mode. -/
theorem two_graphs (ha : 1 < a) (hab : a < b) (hb : b < lam) :
    GraphProperties (system ha (ha.trans hab) false) (sectionMap false a) a b a ∧
    GraphProperties (system ha (ha.trans hab) true) (sectionMap true b) a b b ∧
    0 < exponent a ∧ exponent a < exponent b ∧ exponent b < 1 := by
  exact ⟨graph_properties ha hab hb false, graph_properties ha hab hb true,
    (exponent_mem ha (hab.trans hb)).1,
    div_lt_div_of_pos_right (log_lt_log (zero_lt_one.trans ha) hab) (log_pos one_lt_lam),
    (exponent_mem (ha.trans hab) hb).2⟩

end
end InvariantGraphs.ExampleCat
