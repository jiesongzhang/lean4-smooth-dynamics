import PesinBridge.GapHolonomy
import PesinBridge.GapCone

/-!
# Matching on arbitrary parallel coordinate slices

At depth n a pulled-back graph of the prescribed target slice has
a point with the same slow coordinate as the first backward orbit.
Cone bounds then control the whole segment. Taking nested intersections
in the terminal slice produces one partner for the full past.
-/

open Set Metric
open RenormalisationCLT.Pesin.Maldonado

noncomputable section

namespace SmoothDynamics.Pesin

variable {du ds : ℕ} {a b K δ σ t D : ℝ}

namespace GapSequence

variable (S : GapSequence du ds a b K δ)

theorem continuous_past (n : ℕ) : Continuous (fun p => S.past p n) := by
  induction n with
  | zero => exact continuous_id
  | succ i ih => exact (S.F (-((i+1 : ℕ) : ℤ))).symm.continuous.comp ih

/-- A closed condition on both endpoints for each finite segment. -/
theorem isClosed_tracks (t D : ℝ) (n : ℕ) :
    IsClosed {z : Coord du ds × Coord du ds | S.Tracks t D n z.1 z.2} := by
  unfold Tracks
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le
    (((S.continuous_past i).comp continuous_fst).sub
      ((S.continuous_past i).comp continuous_snd)).norm continuous_const

/-- Compactness at depth zero and nesting suffice to pass from finite
partner segments to a partner for all depths at once. -/
theorem exists_partner_of_finite (p : Coord du ds) (u : Eu du)
    (h : ∀ n, ∃ c : Eu ds, S.Tracks t D n p (u,c)) :
    ∃ c : Eu ds, ∀ n, S.Tracks t D n p (u,c) := by
  let B (n : ℕ) := {c : Eu ds | S.Tracks t D n p (u,c)}
  have hc (n : ℕ) : IsClosed (B n) :=
    (S.isClosed_tracks t D n).preimage
      (show Continuous (fun c : Eu ds => (p, (u,c))) by fun_prop)
  have h0 : IsCompact (B 0) := by
    refine (isCompact_closedBall p.2 D).of_isClosed_subset (hc 0) ?_
    intro c hmem
    have hdist : ‖p - (u,c)‖ ≤ D := by
      simpa only [past, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] using
        (show S.Tracks t D 0 p (u,c) from hmem) 0 le_rfl
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    rw [Prod.norm_def] at hdist
    exact (le_max_right _ _).trans hdist
  have hnest (i : ℕ) : B (i+1) ⊆ B i :=
    fun _ hi j hj => hi j (hj.trans (Nat.le_succ i))
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    B hnest h h0 hc
  exact ⟨c, mem_iInter.mp hc⟩

/-- Existence on a finite segment is an exact intersection at its
oldest slow coordinate in the rescaled model. -/
theorem equal_slow_partner (hσ : 0 ≤ σ) (hb : b - σ ≤ 0)
    (P : ParallelSections ((S.zoom hσ).charts le_rfl hb)
      (ContinuousLinearMap.id ℝ (Coord du ds)) 0)
    (p : Coord du ds) (u : Eu du) (n : ℕ) :
    ∃ c : Eu ds, (S.past p n).2 = (S.past (u,c) n).2 := by
  obtain ⟨G⟩ := P.sheet ((S.zoom hσ).charts_reg le_rfl hb 0) (u,0)
  let z := (((S.zoom hσ).charts le_rfl hb).bwd (0,0) n p).2
  have hmem := G.mem n z
  rw [P.level] at hmem
  have hu : (G.point n z).1 = u := by
    simpa only [Set.mem_ofPred_eq, ContinuousLinearMap.id_apply, add_zero] using hmem
  refine ⟨(G.point n z).2, ?_⟩
  have hq : (u, (G.point n z).2) = G.point n z := Prod.ext hu.symm rfl
  rw [hq]
  have he := congrArg Prod.snd (G.back n z)
  change (((S.zoom hσ).charts le_rfl hb).bwd (0,0) n (G.point n z)).2 =
    (((S.zoom hσ).charts le_rfl hb).bwd (0,0) n p).2 at he
  rw [zoom_bwd, zoom_bwd, Prod.smul_snd, Prod.smul_snd] at he
  exact (smul_right_inj (Real.exp_pos _).ne').mp he.symm

end GapSequence

/-- The same smallness threshold works for all source points, target
levels and depths. -/
theorem exists_equal_slow_scale (du ds : ℕ) (hK : 1 ≤ K) (hgap : max 0 b < a) :
    ∃ d > (0 : ℝ), ∀ δ ∈ Ioo 0 d, ∀ S : GapSequence du ds a b K δ,
      ∀ (p : Coord du ds) (u : Eu du) (n : ℕ),
        ∃ c : Eu ds, (S.past p n).2 = (S.past (u,c) n).2 := by
  have hs : 0 ≤ max 0 b := le_max_left _ _
  have hslow : b - max 0 b ≤ 0 := sub_nonpos.mpr (le_max_right _ _)
  have hl := sub_pos.mpr hgap
  obtain ⟨r, hr, hsec⟩ := exists_parallel_sections (M := ℤ × Coord du ds) hl
  obtain ⟨d, hd, hsmall⟩ := exists_small_chart_error hl hK hl hs hr
  refine ⟨d, hd, ?_⟩
  intro δ hδ S
  obtain ⟨he, _, _, hsl⟩ := hsmall δ hδ
  obtain ⟨P⟩ := hsec _ he hsl (S.zoom hs).shift _ du ds ((S.zoom hs).charts le_rfl hslow)
    (ContinuousLinearMap.id ℝ (Coord du ds)) 0 (by simp)
  exact S.equal_slow_partner hs hslow P

set_option maxHeartbeats 1000000 in
/-- On every parallel level a partner exists whose entire past tracks at
the required rate. The distance constant equals the horizontal gap. -/
theorem exists_gap_partner_scale (du ds : ℕ) (hK : 1 ≤ K)
    (hb : max 0 b < t) (ha : t < a) :
    ∃ d > (0 : ℝ), ∀ δ ∈ Ioo 0 d, ∀ S : GapSequence du ds a b K δ,
      ∀ p : Coord du ds, ∀ u : Eu du, ∃ c : Eu ds, ∀ n, S.Tracks t ‖p.1-u‖ n p (u,c) := by
  obtain ⟨r, hr, hsections⟩ := exists_equal_slow_scale du ds hK (hb.trans ha)
  obtain ⟨s, hs, hbounds⟩ := GapSequence.exists_cone_error hb ha
  refine ⟨min r s, lt_min hr hs, ?_⟩
  intro δ hδ S p u
  obtain ⟨hδr, hδs⟩ := lt_min_iff.mp hδ.2
  obtain ⟨hlo, hhi⟩ := hbounds δ ⟨hδ.1, hδs⟩
  refine S.exists_partner_of_finite (t := t) (D := ‖p.1-u‖) p u ?_
  intro n
  obtain ⟨c, he⟩ := hsections δ ⟨hδ.1, hδr⟩ S p u n
  have hn := S.tracks_of_equal_slow (p := p) (q := (u,c)) (n := n) hlo hhi he
  exact ⟨c, hn⟩

end SmoothDynamics.Pesin
