module

public import Billiards.OpticsChain

@[expose] public section

/-!
# Uniform stability of the solved trajectories

Changing the endpoints changes the base vectors in the terminal rows.
The resulting estimates are independent of the number of reflections.
They concern genuine solved arrays, not truncated iterations.
-/

noncomputable section

open Filter Topology

namespace Billiards.Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ρ δ : ℝ} {x y z a b : E}

theorem chord_move_base (hr : |ρ| ≤ (1:ℝ)/1024) (ha : 1 ≤ ‖a‖)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖a-b‖ ≤ δ) :
    ‖dir (chord ρ a x y) - dir (chord ρ b x y)‖ ≤ 4 * δ := by
  have he : chord ρ a x y - chord ρ b x y = a - b := by
    unfold chord
    abel
  have hg := dir_dist_le (chord_length hr ha hx hy) (chord ρ b x y)
  rw [he] at hg
  linarith

theorem Row.move_base (D F : Row E)
    (hr : |ρ| ≤ (1:ℝ)/1024) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (ha : ‖D.a - F.a‖ ≤ δ) (hb : ‖D.b - F.b‖ ≤ δ) :
    ‖D.update ρ x y z - F.update ρ x y z‖ ≤ 32 * δ := by
  have h := D.no_cancellation hr hx hy hz
  have hl := chord_move_base hr D.leftLength hx hy ha
  have hu := chord_move_base hr D.rightLength hx hz hb
  have ht := add_dist_le (dir (chord ρ D.a x y)) (dir (chord ρ D.b x z))
    (dir (chord ρ F.a x y)) (dir (chord ρ F.b x z))
  have hd := dir_dist_le (show (1:ℝ)/2 ≤ ‖dir (chord ρ D.a x y) +
    dir (chord ρ D.b x z)‖ by linarith)
    (dir (chord ρ F.a x y) + dir (chord ρ F.b x z))
  unfold update
  linarith

/-- Keep the same link pattern and perturb the two base chords by at most δ. -/
structure CloseSites (δ : ℝ) (D F : Site E) : Prop where
  left : ‖D.row.a - F.row.a‖ ≤ δ
  right : ‖D.row.b - F.row.b‖ ≤ δ
  prev_eq : D.usePrev = F.usePrev
  next_eq : D.useNext = F.useNext

theorem CloseSites.refl (hδ : 0 ≤ δ) (D : Site E) : CloseSites δ D D :=
  ⟨by simpa using hδ, by simpa using hδ, rfl, rfl⟩

variable {S T : ℤ → Site E} {X Y : ℤ → E}

theorem sweep_move_base (hr : |ρ| ≤ (1:ℝ)/1024)
    (hx : ∀ i, ‖X i‖ ≤ 1) {i : ℤ} (h : CloseSites δ (S i) (T i)) :
    ‖sweep S ρ X i - sweep T ρ X i‖ ≤ 32 * δ := by
  unfold sweep
  rw [h.prev_eq, h.next_eq]
  exact (S i).row.move_base (T i).row hr (hx i)
    (pick_bound _ (hx _)) (pick_bound _ (hx _)) h.left h.right

/-- Uniform Lipschitz continuity of all solved normals in the base data,
with constant independent of the length of the chain. -/
theorem Solves.stability (hx : Solves S ρ X) (hy : Solves T ρ Y)
    (hr : |ρ| ≤ (1:ℝ)/1024) (h : ∀ i, CloseSites δ (S i) (T i))
    (i : ℤ) : ‖X i - Y i‖ ≤ 64 * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (h 0).left
  have hbound : ∀ (k : ℕ) (j : ℤ), ‖X j - Y j‖ ≤ 64 * δ + tail k := by
    intro k
    induction k with
    | zero =>
      intro j
      rw [tail, pow_zero, mul_one]
      linarith [norm_sub_le (X j) (Y j), hx.bound j, hy.bound j]
    | succ k ih =>
      intro j
      have hu : ‖sweep S ρ X j - sweep S ρ Y j‖ ≤ (64 * δ + tail k)/2 :=
        sweep_contract hr hx.bound rfl (ih j) (ih (j-1)) (ih (j+1))
      have hv := sweep_move_base hr hy.bound (h j)
      have ht := norm_sub_le_norm_sub_add_norm_sub
        (sweep S ρ X j) (sweep S ρ Y j) (sweep T ρ Y j)
      rw [hx j, hy j, tail_next]
      linarith
  have hc : Tendsto (fun _ : ℕ => 64 * δ) atTop (𝓝 (64 * δ)) := tendsto_const_nhds
  have hl : Tendsto (fun _ : ℕ => ‖X i - Y i‖) atTop (𝓝 ‖X i - Y i‖) :=
    tendsto_const_nhds
  simpa only [add_zero] using
    le_of_tendsto_of_tendsto' hl (hc.add tail_tendsto) (fun k => hbound k i)

end Billiards.Optics
