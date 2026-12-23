import PesinBridge.RecurrentComparison
import PesinBridge.SeparatedCenters
import PesinBridge.TerminalPacking

/-!
# Bounded overlap from comparison at the oldest orbit point

Give each returning center a comparison on a closed neighborhood for a
continuous symmetric distance d, with a source region containing all
eligible neighbors. Where two source regions meet, it suffices to compare
d to Euclidean separation at the terminal time, and bound that separation
by the neighborhood scale. The selected family then covers the full
returning slice with a multiplicity bound independent of depth.
-/

open Set Filter MeasureTheory
open scoped ENNReal Classical
open RenormalisationCLT.Pesin.Maldonado

namespace SmoothDynamics.Pesin

variable {X : Type} [MetricSpace X] {du ds k : ℕ} {a l K δ β γ D L : ℝ}

/-- The scale, coordinate map and distance can depend on the depth.
No triangle inequality, finite cover or overlap bound is required. -/
def TerminalComparison (du ds k : ℕ) (a l K δ β γ D L : ℝ) (n : ℕ)
    (U : Set (Eu ds)) (C : Set X) (ρ : X → Eu ds) : Prop :=
  ∃ (d : X → X → ℝ) (r : ℝ) (W : X → Set (Eu ds)) (z : X → Eu k),
    0 < r ∧ ContinuousOn (Function.uncurry d) (C ×ˢ C) ∧
    (∀ x ∈ C, d x x = 0) ∧ (∀ x ∈ C, ∀ y ∈ C, d x y = d y x) ∧
    (∀ x ∈ C, SupportedPacket du ds a l K δ β γ D n U
      (ρ '' (C ∩ {y | d x y ≤ r})) (W x)) ∧
    ∀ x ∈ C, ∀ y ∈ C, (W x ∩ W y).Nonempty →
      d x y ≤ L * dist (z x) (z y) ∧ dist (z x) (z y) ≤ L * r

/-- A single multiplicity works at all scales and for all compact
slices, including empty slices. The mass factor is one. -/
theorem exists_packet_bound (k : ℕ) (hL : 0 < L) :
    ∃ m : ℕ, ∀ {n : ℕ} {U : Set (Eu ds)} {C : Set X} {ρ : X → Eu ds},
      IsCompact C → ContinuousOn ρ C →
      TerminalComparison du ds k a l K δ β γ D L n U C ρ →
      ∀ κ : Measure (Eu ds), PacketCover du ds a l K δ β γ D κ U m n (κ (ρ '' C)) := by
  obtain ⟨m, hm⟩ := exists_multiplicity_bound k (L * L)
  refine ⟨m, ?_⟩
  rintro n U C ρ hc hρ ⟨d, r, W, z, hr, hd, hself, hsymm, hlocal, hpair⟩ κ
  obtain ⟨N, p, hp, hsep, hcover⟩ := exists_separated_centers hc d hd hself hsymm hr
  let V := fun i => ρ '' (C ∩ {y | d (p i) y ≤ r})
  refine ⟨N, V, W ∘ p, ?_, ?_, fun i => hlocal _ (hp i), ?_⟩
  · intro i
    have hi : ContinuousOn (d (p i)) C :=
      hd.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hy => ⟨hp i, hy⟩)
    have hc' : IsCompact (C ∩ {y | d (p i) y ≤ r}) :=
      hc.of_isClosed_subset (hi.preimage_isClosed_of_isClosed hc.isClosed isClosed_Iic)
        inter_subset_left
    exact hc'.image_of_continuousOn (hρ.mono inter_subset_left)
  · refine le_trans (measure_mono ?_) (measure_iUnion_fintype_le κ V)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := hcover x hx
    exact mem_iUnion.mpr ⟨i, mem_image_of_mem ρ ⟨hx, hi⟩⟩
  · apply ae_of_all
    apply hm N (W ∘ p) (z ∘ p) (r / L) (div_pos hr hL)
    intro i j hij h
    obtain ⟨h₁, h₂⟩ := hpair _ (hp i) _ (hp j) h
    refine ⟨(div_lt_iff₀ hL).mpr ?_, h₂.trans_eq ?_⟩
    · rw [mul_comm]
      exact (hsep i j hij).trans_le h₁
    · rw [mul_assoc, mul_div_cancel₀ _ hL.ne']

end SmoothDynamics.Pesin

namespace InvariantGraphs.FastBox

open SmoothDynamics.Pesin

variable {X : Type} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {f : X ≃ X} {t : ℝ} {k du : ℕ}
    (b : FastBox μ f t k du) {a l K δ β γ D : ℝ} {s : Eu du}

/-- A local, pairwise hypothesis on returning centers suffices for
the packing input of the entropy and saturation theorem. -/
theorem returnPacking_of_terminal (hi : Continuous f.symm)
    (h : ∀ C ⊆ b.A, IsCompact C → 0 < μ C → ∀ᵐ u ∂modelVol du,
      ∃ L > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
        TerminalComparison du (k-du) k a l K δ β γ D L n
          (b.label s '' (C ∩ b.π ⁻¹' {u})) (C ∩ f.symm^[n] ⁻¹' C ∩ b.π ⁻¹' {u}) b.ρ) :
    b.ReturnPacking s a l K δ β γ D := by
  intro C hC hc hp
  filter_upwards [h C hC hc hp] with u hu
  obtain ⟨L, hL, hl⟩ := hu
  obtain ⟨m, hm⟩ := exists_packet_bound (X := X) (du := du) (ds := k-du)
    (a := a) (l := l) (K := K) (δ := δ) (β := β) (γ := γ) (D := D) k hL
  refine ⟨m, 1, one_pos, ?_⟩
  filter_upwards [hl] with n hn
  rw [ENNReal.ofReal_one, one_mul]
  have hc' := hc.inter_right (hc.isClosed.preimage (hi.iterate n))
  have hsub := inter_subset_left (s := C) (t := (f.symm^[n]) ⁻¹' C) |>.trans hC
  exact hm (hc'.of_isClosed_subset ((b.cont_π.mono hsub).preimage_isClosed_of_isClosed
    hc'.isClosed isClosed_singleton) inter_subset_left)
    (b.cont_ρ.mono (inter_subset_left.trans hsub)) hn _

end InvariantGraphs.FastBox
