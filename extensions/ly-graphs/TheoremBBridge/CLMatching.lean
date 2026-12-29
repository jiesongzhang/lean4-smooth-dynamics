import TheoremBBridge.CLFlow

/-!
# Bounded inhomogeneous matching of two trajectories

The center coordinate at time zero is held fixed. The equations used
for an actual center leaf now include a bounded forcing term, namely
the error of the second map along the orbit of the first map.
-/

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.Center.Shadow
noncomputable section

variable {r : Fin 3 → ℝ} {ρ δ K C : ℝ} {B : ℤ → Coeff → Coeff}

structure AffineRows (B : ℤ → Coeff → Coeff) (r : Fin 3 → ℝ) (δ C : ℝ) : Prop where
  bound : ∀ n, ‖B n 0‖ ≤ C
  error : ∀ n v w i, |B n v i - B n w i - r i * (v i - w i)| ≤ δ * ‖v-w‖

def normalized (B : ℤ → Coeff → Coeff) (n : ℤ) (v : Coeff) := B n v - B n 0

variable (G : Gap r ρ δ K) (A : AffineRows B r δ C)

include A in
theorem normalized_rows : Rows (normalized B) r δ := by
  refine ⟨by simp [normalized],?_⟩
  intro n v w i
  simp only [normalized,Pi.sub_apply,sub_sub_sub_cancel_right]
  exact A.error n v w i

include A in
theorem bound_pos : 0 ≤ C := (norm_nonneg _).trans (A.bound 0)

include G A

theorem step_le {v w : ℤ → Coeff} {d : ℝ}
    (hd : ∀ n, ‖v n - w n‖ ≤ d) (n : ℤ) :
    ‖step B r ρ 0 v n - step B r ρ 0 w n‖ ≤ K*d := by
  have h := step_bound G (normalized_rows A) (s := 0) (t := 0) hd n
  have hp := mul_nonneg G.pos ((norm_nonneg _).trans (hd n))
  rw [sub_self,abs_zero,max_eq_right hp] at h
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  ext i
  simp only [Pi.sub_apply,step,normalized]
  split
  · rfl
  split <;> ring

theorem step_zero (n : ℤ) : ‖step B r ρ 0 (fun _ => 0) n‖ ≤ C / ρ := by
  have hC := bound_pos A
  refine (pi_norm_le_iff_of_nonneg (div_nonneg hC G.rate.le)).mpr ?_
  intro i
  rw [Real.norm_eq_abs,step]
  have hb (m : ℤ) : |B m 0 i| ≤ C := (coeff_le _ _).trans (A.bound m)
  split
  · rw [abs_zero]
    exact div_nonneg hC G.rate.le
  split
  · rw [abs_div,abs_of_pos (ratio_pos G.rate _)]
    exact div_le_div₀ hC (hb _) G.rate (ratio_lower G.rate G.shrink _)
  have hi : i = 2 ∨ i = 1 ∧ n < 0 := by omega
  have hr : ρ ≤ |r i| :=
    (ratio_lower G.rate G.shrink n).trans ((le_add_of_nonneg_right G.error.le).trans
      ((G.backward hi).trans (mul_le_of_le_one_left (abs_nonneg _) G.small.le)))
  simp only [Pi.zero_apply,mul_zero,zero_sub,sub_zero,abs_div,abs_neg]
  exact div_le_div₀ hC (hb _) G.rate hr

theorem step_norm (v : Seq) (n : ℤ) : ‖step B r ρ 0 v n‖ ≤ K*‖v‖ + C / ρ := by
  refine (norm_le_norm_sub_add _ (step B r ρ 0 (fun _ => 0) n)).trans ?_
  exact add_le_add (step_le G A (v := v) (w := fun _ => 0)
    (fun n => by rw [sub_zero]; exact v.norm_coe_le_norm n) _) (step_zero G A n)

def update (G : Gap r ρ δ K) (A : AffineRows B r δ C) (v : Seq) : Seq :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete _ _ (step_norm G A v)

theorem contracting : ContractingWith (⟨K,G.pos⟩ : ℝ≥0) (update G A) := by
  refine ⟨G.small,LipschitzWith.of_dist_le_mul ?_⟩
  intro v w
  change dist (update G A v) (update G A w) ≤ K * dist v w
  rw [dist_eq_norm,dist_eq_norm]
  refine (BoundedContinuousFunction.norm_le (mul_nonneg G.pos (norm_nonneg _))).mpr ?_
  intro n
  exact step_le G A (v := v) (w := w) (fun i => (v-w).norm_coe_le_norm i) n

def orbit (G : Gap r ρ δ K) (A : AffineRows B r δ C) : Seq :=
  (contracting G A).fixedPoint (update G A)

theorem orbit_eq (n : ℤ) : step B r ρ 0 (orbit G A) n = orbit G A n :=
  congrArg (fun u : Seq => u n) (contracting G A).fixedPoint_isFixedPt.eq

theorem orbit_bound : ‖orbit G A‖ ≤ (C / ρ) / (1-K) := by
  have h : ‖orbit G A‖ ≤ K*‖orbit G A‖ + C/ρ := by
    have hp := add_nonneg (mul_nonneg G.pos (norm_nonneg (orbit G A)))
      (div_nonneg (bound_pos A) G.rate.le)
    refine (BoundedContinuousFunction.norm_le hp).mpr fun i => ?_
    exact (congrArg norm (orbit_eq G A i)).symm.trans_le (step_norm G A _ i)
  rw [le_div_iff₀ (sub_pos.mpr G.small)]
  linarith

theorem orbit_height : orbit G A 0 1 = 0 := by
  have h := congrFun (orbit_eq G A 0) 1
  simpa [step] using h.symm

theorem orbit_rec (n : ℤ) :
    B n (orbit G A n) = ratio ρ n • orbit G A (n+1) := by
  ext i
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases hi : i = 2 ∨ i = 1 ∧ n < 0
  · have h := congrFun (orbit_eq G A n) i
    rw [step,ite_eq_right (by omega),ite_eq_right (by omega),
      div_eq_iff (abs_pos.mp (G.nonzero hi))] at h
    linarith
  have h := congrFun (orbit_eq G A (n+1)) i
  rw [step,ite_eq_right (by omega),ite_eq_left (by omega),add_sub_cancel_right,
    div_eq_iff (ratio_pos G.rate n).ne'] at h
  exact h.trans (mul_comm _ _)

theorem orbit_unique {v : Seq} (h0 : v 0 1 = 0)
    (h : ∀ n, B n (v n) = ratio ρ n • v (n+1)) : v = orbit G A := by
  apply (contracting G A).fixedPoint_unique
  ext n i
  change step B r ρ 0 v n i = v n i
  rw [step]
  split
  · rename_i hn
    rw [hn.1,hn.2,h0]
  split
  · rw [h,sub_add_cancel,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _
      (ratio_pos G.rate _).ne']
  have hi : i = 2 ∨ i = 1 ∧ n < 0 := by omega
  rw [h,Pi.smul_apply,smul_eq_mul,div_eq_iff (abs_pos.mp (G.nonzero hi))]
  ring

end
end LedrappierYoung.StrongArc.Cone.Center.Shadow

/-! # Continuous dependence of the matching trajectory -/

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.Center.Shadow
noncomputable section

variable {r : Fin 3 → ℝ} {ρ δ K C : ℝ}
    {X : Type} [TopologicalSpace X] {D : X → ℤ → Coeff → Coeff}

theorem orbit_continuous (G : Gap r ρ δ K) (H : ∀ x, AffineRows (D x) r δ C)
    (h : ∀ n, Continuous (fun q : X × Coeff => D q.1 n q.2)) (n : ℤ) :
    Continuous fun x => orbit G (H x) n := by
  let v (m : ℕ) (x : X) := (update G (H x))^[m] 0
  have hv (m : ℕ) (k : ℤ) : Continuous fun x => v m x k := by
    induction m generalizing k with
    | zero => exact continuous_const
    | succ m ih =>
      refine continuous_pi fun j => ?_
      simp only [v,Function.iterate_succ_apply']
      change Continuous fun x => step (D x) r ρ 0 (v m x) k j
      have hh (l : ℤ) : Continuous (fun x => D x l (v m x l) j) :=
        (continuous_apply j).comp ((h l).comp (continuous_id.prodMk (ih l)))
      by_cases h₀ : j = 1 ∧ k = 0
      · simp only [step,ite_eq_left h₀]
        exact continuous_const
      by_cases h₁ : j = 0 ∨ j = 1 ∧ 0 < k
      · simp only [step,ite_eq_right h₀,ite_eq_left h₁]
        exact (hh (k-1)).div_const _
      simp only [step,ite_eq_right h₀,ite_eq_right h₁]
      exact ((continuous_const.mul ((continuous_apply j).comp (ih (k+1)))).sub
        ((hh k).sub (continuous_const.mul ((continuous_apply j).comp (ih k))))).div_const _
  have hdist (x : X) (m : ℕ) :
      dist (v m x n) (orbit G (H x) n) ≤ K^m * ((C / ρ) / (1-K)) := by
    rw [dist_eq_norm]
    refine ((v m x - orbit G (H x)).norm_coe_le_norm n).trans ?_
    rw [← dist_eq_norm]
    have hi := (contracting G (H x)).2.iterate m
    have he : (update G (H x))^[m] (orbit G (H x)) = orbit G (H x) :=
      ((contracting G (H x)).fixedPoint_isFixedPt.iterate m).eq
    have hd := hi.dist_le_mul 0 (orbit G (H x))
    rw [he,dist_zero_left] at hd
    change _ ≤ ((⟨K,G.pos⟩ : ℝ≥0)^m : ℝ≥0) * ‖orbit G (H x)‖ at hd
    have hp : (((⟨K,G.pos⟩ : ℝ≥0)^m : ℝ≥0) : ℝ) = K^m := NNReal.coe_pow _ _
    refine hd.trans ?_
    rw [hp]
    exact mul_le_mul_of_nonneg_left (orbit_bound G (H x)) (pow_nonneg G.pos _)
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one G.pos G.small).mul_const
    ((C / ρ) / (1-K))
  rw [zero_mul] at ht
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))).exists
  filter_upwards [(Metric.tendsto_nhds.mp ((hv m n).tendsto x)) (ε/3) (by positivity)]
    with y hy
  refine (dist_triangle4 _ (v m y n) (v m x n) _).trans_lt ?_
  have h₁ : dist (orbit G (H y) n) (v m y n) < ε/3 := by
    rw [dist_comm]
    exact (hdist y m).trans_lt hm
  have h₂ : dist (v m x n) (orbit G (H x) n) < ε/3 := (hdist x m).trans_lt hm
  linarith

end
end LedrappierYoung.StrongArc.Cone.Center.Shadow

/-!
## A canonical homeomorphism matching the center foliations

Suppose that two lifts share the same row estimates and are at bounded
distance. A trajectory of one is matched with the unique trajectory of
the other that agrees in height at time zero and stays within the
two-sided weighted class. The construction is symmetric in the maps.
-/

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.Center.Shadow
noncomputable section

variable {r : Fin 3 → ℝ} {ρ δ K C : ℝ} {F T S : Coeff ≃ₜ Coeff} {x y z : Coeff}

def Related (F T : Coeff ≃ₜ Coeff) (ρ : ℝ) (x y : Coeff) : Prop :=
  ∃ R : ℝ, ∀ n : ℤ, ρ^n.natAbs * ‖traj T y n - traj F x n‖ ≤ R

theorem Related.symm (h : Related F T ρ x y) : Related T F ρ y x := by
  obtain ⟨R,h⟩ := h
  refine ⟨R,fun n => ?_⟩
  rw [norm_sub_rev]
  exact h n

theorem Related.trans (h : Related F T ρ x y) (h' : Related T S ρ y z) (hp : 0 < ρ) :
    Related F S ρ x z := by
  obtain ⟨R,hR⟩ := h
  obtain ⟨D,hD⟩ := h'
  refine ⟨D+R,fun n => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ (traj T y n) _)
    (pow_nonneg hp.le _)).trans ?_
  rw [mul_add]
  exact add_le_add (hD n) (hR n)

theorem Related.next (h : Related F T ρ x y) (hp : 0 < ρ) (hρ : ρ < 1) :
    Related F T ρ (F x) (T y) := by
  have he (U : Coeff ≃ₜ Coeff) (v : Coeff) (n : ℤ) :
      traj U (U v) n = traj U v (n+1) := by
    have hh (m : ℤ) : U (traj U v (m+1)) = traj U v (m+1+1) := traj_next U v _
    have ht := traj_unique (F := U) (Y := fun m => traj U v (m+1)) hh n
    rw [← traj_next U v 0,traj_zero] at ht
    exact ht.symm
  obtain ⟨R,hR⟩ := h
  refine ⟨R/ρ,fun n => ?_⟩
  rw [he,he,le_div_iff₀ hp,mul_right_comm,← pow_succ]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hp.le hρ.le (show (n+1).natAbs ≤ n.natAbs + 1 by omega))
    (norm_nonneg _)).trans (hR (n+1))

def Close (F T : Coeff ≃ₜ Coeff) (C : ℝ) := ∀ x, ‖T x - F x‖ ≤ C

theorem Close.symm (h : Close F T C) : Close T F C := fun x => by
  rw [norm_sub_rev]; exact h x

def forcing (F T : Coeff ≃ₜ Coeff) (ρ : ℝ) (x : Coeff) (n : ℤ) (v : Coeff) :=
  (scale ρ n)⁻¹ • (T (traj F x n + scale ρ n • v) - F (traj F x n))

variable (G : Gap r ρ δ K) (B : Chords T r δ) (D : Close F T C)

include G B D in
theorem forcing_rows (x : Coeff) : AffineRows (forcing F T ρ x) r δ C := by
  refine ⟨?_,?_⟩
  · intro n
    rw [forcing,smul_zero,add_zero,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (scale_pos G.rate _)),scale,inv_inv]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ G.rate.le G.shrink.le)).trans
      (D _)
  intro n v w i
  let y := traj F x n
  let d := scale ρ n
  have hd := (scale_pos G.rate n).ne'
  have h := B (y + d • v) (y + d • w) i
  rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
    Pi.add_apply,Pi.add_apply,add_sub_add_left_eq_sub,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,← mul_sub] at h
  have hv (a : ℝ) : d⁻¹ * a - r i * (v i - w i) =
      d⁻¹ * (a - r i * (d * (v i - w i))) := by
    have hn : d ≠ 0 := hd
    field_simp
  simp only [forcing,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,← mul_sub,
    sub_sub_sub_cancel_right]
  rw [hv,abs_mul,abs_inv]
  exact (inv_mul_le_iff₀ (abs_pos.mpr hd)).mpr (h.trans_eq (by ring))

def matchPoint (G : Gap r ρ δ K) (B : Chords T r δ) (D : Close F T C) (x : Coeff) :=
  x + orbit G (forcing_rows G B D x) 0

include G B D

theorem height (x : Coeff) : matchPoint G B D x 1 = x 1 := by
  rw [matchPoint,Pi.add_apply,orbit_height,add_zero]

theorem continuous_match : Continuous (matchPoint G B D) := by
  refine continuous_id.add (orbit_continuous G (forcing_rows G B D) ?_ 0)
  intro n
  have h := (traj_continuous F n).comp (continuous_fst (Y := Coeff))
  exact (continuous_const (y := (scale ρ n)⁻¹)).smul
    ((T.continuous.comp (h.add ((continuous_const (y := scale ρ n)).smul continuous_snd))).sub
      (F.continuous.comp h))

theorem displacement (x : Coeff) :
    ‖matchPoint G B D x - x‖ ≤ (C / ρ) / (1-K) := by
  rw [matchPoint,add_sub_cancel_left]
  exact ((orbit G (forcing_rows G B D x)).norm_coe_le_norm 0).trans (orbit_bound G _)

theorem matched (x : Coeff) : Related F T ρ x (matchPoint G B D x) := by
  let u := orbit G (forcing_rows G B D x)
  let Y (m : ℤ) := traj F x m + scale ρ m • u m
  have he (m : ℤ) : T (Y m) = Y (m+1) := by
    have hh := orbit_rec G (forcing_rows G B D x) m
    change forcing F T ρ x m (u m) = ratio ρ m • u (m+1) at hh
    have hc := congrArg (fun a : Coeff => scale ρ m • a) hh
    simp only [forcing,smul_inv_smul₀ (scale_pos G.rate m).ne',smul_smul,
      scale_next G.rate,traj_next] at hc
    exact sub_eq_iff_eq_add'.mp hc
  have h₀ : Y 0 = matchPoint G B D x := by
    simp only [Y,traj_zero,scale,Int.natAbs_zero,pow_zero,inv_one,one_smul]
    rfl
  refine ⟨‖u‖,fun n => ?_⟩
  rw [← h₀,← traj_unique he n]
  unfold Y
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (scale_pos G.rate n),
    scale,← mul_assoc,mul_inv_cancel₀ (pow_pos G.rate _).ne',one_mul]
  exact u.norm_coe_le_norm _

theorem match_iff (x y : Coeff) :
    matchPoint G B D x = y ↔ Related F T ρ x y ∧ y 1 = x 1 := by
  constructor
  · rintro rfl
    exact ⟨matched G B D x,height G B D x⟩
  rintro ⟨h,he⟩
  have hh : Tracks T ρ (matchPoint G B D x) y :=
    (matched G B D x).symm.trans h G.rate
  have hu := graph_unique G B hh
  rwa [he,height,sub_self,graph_zero] at hu

variable (A : Chords F r δ)

include A in
theorem left_inverse :
    Function.LeftInverse (matchPoint G A D.symm) (matchPoint G B D) := fun x =>
  (match_iff G A D.symm _ _).mpr ⟨(matched G B D x).symm,(height G B D x).symm⟩

def transfer (G : Gap r ρ δ K) (A : Chords F r δ) (B : Chords T r δ) (D : Close F T C) :
    Coeff ≃ₜ Coeff where
  toFun := matchPoint G B D
  invFun := matchPoint G A D.symm
  left_inv := left_inverse G B D A
  right_inv := left_inverse G A D.symm B
  continuous_toFun := continuous_match G B D
  continuous_invFun := continuous_match G A D.symm

include A in
theorem transfer_flow (x : Coeff) (s : ℝ) :
    transfer G A B D (graph G A x s) = graph G B (transfer G A B D x) s := by
  have h : Related F F ρ x (graph G A x s) := graph_tracks G A x s
  have h' : Related T T ρ (matchPoint G B D x) (graph G B (matchPoint G B D x) s) :=
    graph_tracks G B _ _
  refine (match_iff G B D (graph G A x s) (graph G B (matchPoint G B D x) s)).mpr
    ⟨(h.symm.trans (matched G B D x) G.rate).trans h' G.rate,?_⟩
  rw [graph_height,graph_height,height]

include A in
theorem transfer_map (x : Coeff) :
    transfer G A B D (F x) = graph G B (T (transfer G A B D x))
      (F x 1 - T (transfer G A B D x) 1) := by
  have h := (matched G B D x).next G.rate G.shrink
  have h' : Related T T ρ (T (transfer G A B D x))
      (graph G B (T (transfer G A B D x)) (F x 1 - T (transfer G A B D x) 1)) :=
    graph_tracks G B _ _
  refine (match_iff G B D (F x) _).mpr ⟨h.trans h' G.rate,?_⟩
  rw [graph_height,add_sub_cancel]

end
end LedrappierYoung.StrongArc.Cone.Center.Shadow
