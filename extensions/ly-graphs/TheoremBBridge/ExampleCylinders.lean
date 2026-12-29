import TheoremBBridge.ExampleJointRadius
import TheoremBBridge.ExampleRatioLaw

/-!
# Comparing the two cylinder masses with a conditional graph ball

We localize both the long base cylinder and the shorter fine cylinder
on the same measurable block. Its membership is eventually automatic
for almost every point. The comparison uses full conditional measures.
-/

open Filter Real Set MeasureTheory
open scoped Topology ENNReal NNReal
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open RenormalisationCLT.Pesin

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c t τ r : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane}

open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalCylinder
open SmoothDynamics.GrowthTransport

variable {P : MeasurablePartition X} {B : Type} [MeasurableSpace B] [StandardBorelSpace B]
    {q : X → B} {g : X → X × Plane}

variable {s ε : ℝ}

private theorem full_labels (hq : FastRefinement haar T F.toEquiv τ g P.index q) :
    ∃ Z : Set X, MeasurableSet Z ∧ (∀ᵐ x ∂haar, x ∈ Z) ∧
      ∀ x ∈ Z, ∀ y ∈ Z, ∀ m : ℕ, q (T^[m] y) = q (T^[m] x) →
        P.index y = P.index x ∧ g y ∈ FastLeaf F.toEquiv τ (g x) ∧
        P.index (T^[m] y) = P.index (T^[m] x) := by
  obtain ⟨S,hS,hs⟩ := hq.atoms
  obtain ⟨D,hD,hm,hd⟩ := exists_measurable_superset_of_null (ae_iff.mp hS)
  have ha : ∀ᵐ x ∂haar, x ∈ Dᶜ := ae_iff.mpr (by simpa only [not_not,mem_compl_iff,
    ofPred_mem_eq] using hd)
  have hu : Dᶜ ⊆ S := fun _ hx => Classical.byContradiction fun hn => hx (hD hn)
  let Z := ⋂ n : ℕ, (T^[n]) ⁻¹' Dᶜ
  refine ⟨Z, .iInter fun n => (ergodic_T.measurable.iterate n) hm.compl, ?_, ?_⟩
  · exact (ae_all_iff.mpr (fun n => (ergodic_T.toMeasurePreserving.iterate n).quasiMeasurePreserving.ae
      ha)).mono fun _ h => mem_iInter.mpr h
  intro x hx y hy m he
  have hx' (n : ℕ) : T^[n] x ∈ S := hu (mem_iInter.mp hx n)
  have hy' (n : ℕ) : T^[n] y ∈ S := hu (mem_iInter.mp hy n)
  have he' : q y = q x :=
    SmoothDynamics.ConditionalCylinder.antitone hq.increasing x (Nat.zero_le m) he
  have h₀ := (hs x (hx' 0) y (hy' 0)).mp he'
  exact ⟨h₀.1,h₀.2,((hs _ (hx' m) _ (hy' m)).mp he).1⟩

theorem pair_estimate (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (hτ : log c < τ)
    (ht : 0 < t) (p : FastAtoms haar T t P)
    (hq : FastRefinement haar T F.toEquiv τ (sectionMap i c) P.index q)
    (hs : 0 < s) (hu : s < log lam) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ x ∂haar, ∀ᶠ n : ℕ in atTop,
      exp (-ε * n) * mass haar T P.index x n ≤
        (law haar P.index x).real (sectionMap i c ⁻¹'
          Metric.closedBall (sectionMap i c x) (K * exp (-(s * exponent c) * n))) *
        (law haar (q ∘ T^[⌊exponent c * n⌋₊]) x).real (atom T P.index x n) := by
  obtain ⟨Z,hmZ,hZ,hqZ⟩ := full_labels hq
  obtain ⟨H,hmH,hH,hline⟩ := line_blocks ht p hs hu
  obtain ⟨K,hK,hjoint⟩ := joint_radius h hc hl hτ.le hs
  let m := fun n : ℕ => ⌊exponent c * n⌋₊
  let G := fun n => (Z ∩ H (m n)) ∩ H n
  have hev : ∀ᵐ x ∂haar, ∀ᶠ n : ℕ in atTop, x ∈ G n := by
    have htend : Tendsto m atTop atTop := tendsto_nat_floor_mul_atTop _ (exponent_mem hc hl).1
    filter_upwards [hZ,hH] with x hx hh
    filter_upwards [htend.eventually hh,hh] with n h₁ h₂ using ⟨⟨hx,h₁⟩,h₂⟩
  refine ⟨K,hK,?_⟩
  refine ratio_law_of_eventually_mem haar (b := fun n => q ∘ T^[m n])
    (p := fun n => P.index ∘ T^[n]) (ρ := fun n => K * exp (-(s * exponent c) * n))
    h.continuous.measurable P.measurable_index
    (fun _ => hq.meas.comp (ergodic_T.measurable.iterate _))
    (fun _ => P.measurable_index.comp (ergodic_T.measurable.iterate _))
    (fun _ => (hmZ.inter (hmH _)).inter (hmH _)) he hev ?_
  intro n x hx y hy hxy
  obtain ⟨h₀,hfast,h₁⟩ := hqZ x hx.1.1 y hy.1.1 (m n) hxy
  refine ⟨h₀,?_⟩
  intro z hz
  obtain ⟨u,hu',hu₀⟩ := hline _ x hx.1.2 y h₁
  obtain ⟨v,hv',hv₀⟩ := hline _ y hy.2 z hz
  rw [← hv',← hu']
  rw [← hu'] at hfast
  exact hjoint x u v n hu₀ hv₀ hfast

end
end LedrappierYoung.CatModel
