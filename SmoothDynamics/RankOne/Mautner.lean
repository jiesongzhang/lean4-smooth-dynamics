/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.PeriodicFactor
public import SmoothDynamics.RankOne.BoundedOrbit
public import SmoothDynamics.RankOne.Stabilizer
public import SmoothDynamics.RankOne.Descent
public import SmoothDynamics.RankOne.MetricQuotient
public import SmoothDynamics.RankOne.Unipotent
public import SmoothDynamics.RankOne.Avoidance
public import SmoothDynamics.RankOne.Sections
public import SmoothDynamics.RankOne.Directions

/-!
# A Mautner argument for invariant quotients

A continuous real observable determines a Lie ideal of invisible
translations. We give two proofs that this ideal contains all subaction
displacements. The first uses the strong directions and residual
unipotence. The second assumes a spanning bracket-stable additive
subgroup of lattice logarithms upstairs and derives discreteness of its
projection. Neither argument requires a hyperbolic element.

The preliminary result for an already constructed observable quotient
also applies when its discrete spanning set comes from a different source.
The final theorems pass from generic elements to the entire subgroup and
transport the factorization to smooth submersions.
-/

@[expose] public section

open Function Set

namespace SmoothDynamics.RankOne

variable {X G Q L A E F Γ : Type*}
    [TopologicalSpace X] [CompactSpace X] [Group G] [Group Q]
    [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A]
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [LieModule.IsNilpotent L L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [Field F] [Algebra ℝ F] [CharZero F] [IsAlgClosed F]
    [Group Γ]

variable {R : RightTranslations G X} {φ : X → ℝ} {q : G →* Q} {s : L → G}
    {ρ : Γ →* Module.End ℝ A} {K : Subgroup Γ}

/-- Geometric data for one observable. The lattice logarithms only need
to span over the reals and to be finite in every bounded ball. -/
structure ObservableQuotient (R : RightTranslations G X) (φ : X → ℝ)
    (q : G →* Q) (s : L → G) (π : A →ₗ⁅ℝ⁆ L)
    (e : L ≃ₗ[ℝ] E) (S : Set L) : Prop where
  exponential : R.QuotientExponential φ q s
  joint : Continuous (fun w : L × X ↦ R.act (s w.1) w.2)
  onto : Surjective π
  coordinates : Continuous e.symm
  spans : Submodule.span ℝ S = ⊤
  discrete : ∀ B : ℝ, {y ∈ S | ‖e y‖ ≤ B}.Finite

variable {π : A →ₗ⁅ℝ⁆ L} {e : L ≃ₗ[ℝ] E} {S : Set L}

/-- A symmetry preserving the projected lattice is trivial on the
quotient once torsion is excluded upstairs. -/
theorem ObservableQuotient.trivial
    (D : ObservableQuotient R φ q s π e S) (hφ : Continuous φ)
    (T : Module.End ℝ L) (B : Module.End ℝ A)
    (hi : Injective T) (hm : MapsTo T S S)
    (hπ : ∀ x, π (B x) = T (π x))
    (hB : NoTorsionEigenvalues (B.baseChange F))
    (U : G ≃* G) (g : Equiv.Perm X) (hg : ∀ x, φ (g x) = φ x)
    (ha : ∀ a x, g (R.act a x) = R.act (U a) (g x))
    (ht : ∀ y, q (s (T y)) = q (U (s y))) : T = 1 := by
  have d := D.exponential.translations D.joint hφ
  have hn : ∀ z, NullLine d.displacement z → z = 0 :=
    no_nullLine_of_no_central d.displacement_continuous
      (fun z hz ↦ D.exponential.center_zero z ((d.null_iff z).mp hz)) d.conjugation_invariance
  have hinv : ∀ y, d.displacement (T y) = d.displacement y :=
    d.displacement_invariant T g hg (D.exponential.covariance U g ha T ht)
  apply LinearMap.ext_on D.spans
  intro y hy
  have hb := bounded_in_coordinates (T := T) d.displacement_continuous hn e D.coordinates hinv y
  obtain ⟨n, hpos, hr⟩ :=
    periodic_of_bounded_orbit (T := T) (fun z ↦ ‖e z‖) S D.discrete hi hm hy hb
  exact fixed_in_factor_of_baseChange (F := F) (P := π.toLinearMap) (A := B) (B := T)
    hπ D.onto hB hpos hr

/-- All infinitesimal displacements of the subgroup generate an ideal
in the kernel. The observable itself can be chosen independently for
each application of this result. -/
theorem ObservableQuotient.contains_displacements
    (D : ObservableQuotient R φ q s π e S) (hφ : Continuous φ)
    (T : Γ → Module.End ℝ L)
    (hi : ∀ k ∈ K, Injective (T k))
    (hm : ∀ k ∈ K, MapsTo (T k) S S)
    (hπ : ∀ k ∈ K, ∀ x, π (ρ k x) = T k (π x))
    (hρ : ∀ k ∈ K, NoTorsionEigenvalues ((ρ k).baseChange F))
    (U : Γ → G ≃* G) (g : Γ → Equiv.Perm X)
    (hg : ∀ k ∈ K, ∀ x, φ (g k x) = φ x)
    (ha : ∀ k ∈ K, ∀ a x, g k (R.act a x) = R.act (U k a) (g k x))
    (ht : ∀ k ∈ K, ∀ y, q (s (T k y)) = q (U k (s y))) :
    displacementIdeal ρ K ≤ π.ker := by
  apply (displacementIdeal_le_ker_iff π).mpr
  intro k hk x
  have he := D.trivial hφ (T k) (ρ k) (hi k hk) (hm k hk) (hπ k hk) (hρ k hk)
    (U k) (g k) (hg k hk) (ha k hk) (ht k hk)
  rw [hπ k hk, he, one_apply_eq_self]

/-- Real-valued invariant maps descend through the geometric quotient
once the fibers have been identified with the displacement cosets. -/
theorem ObservableQuotient.continuous_descent
    (D : ObservableQuotient R φ q s π e S) (hφ : Continuous φ)
    (T : Γ → Module.End ℝ L)
    (hi : ∀ k ∈ K, Injective (T k))
    (hm : ∀ k ∈ K, MapsTo (T k) S S)
    (hπ : ∀ k ∈ K, ∀ x, π (ρ k x) = T k (π x))
    (hρ : ∀ k ∈ K, NoTorsionEigenvalues ((ρ k).baseChange F))
    (U : Γ → G ≃* G) (g : Γ → Equiv.Perm X)
    (hg : ∀ k ∈ K, ∀ x, φ (g k x) = φ x)
    (ha : ∀ k ∈ K, ∀ a x, g k (R.act a x) = R.act (U k a) (g k x))
    (ht : ∀ k ∈ K, ∀ y, q (s (T k y)) = q (U k (s y)))
    (expG : A → G) (hexp : ∀ v, q (expG v) = q (s (π v)))
    {Y : Type*} [TopologicalSpace Y] (P : X → Y) (hp : Topology.IsQuotientMap P)
    (hf : ∀ x y, P x = P y → ∃ v ∈ displacementIdeal ρ K, R.act (expG v) x = y) :
    ∃! ψ : Y → ℝ, Continuous ψ ∧ ψ ∘ P = φ := by
  have hD := D.contains_displacements hφ T hi hm hπ hρ U g hg ha ht
  refine existsUnique_continuous_descend hp hφ (fun x y hxy ↦ ?_)
  obtain ⟨v, hv, rfl⟩ := hf x y hxy
  have hz : π v = 0 := LieHom.mem_ker.mp (hD hv)
  have hk : expG v ∈ q.ker := by
    rw [MonoidHom.mem_ker, hexp, hz, D.exponential.zero]
  have hfix := RightTranslations.mem_stabilizer.mp (D.exponential.kernel hk)
  exact (hfix x).symm

end SmoothDynamics.RankOne

namespace SmoothDynamics.RankOne

/-!
## From the strong fibers to the maximal fibers

This second proof uses the strong directions of the original representation.
It constructs the invisible Lie ideal directly and does not use a lattice,
the exponential on an unknown quotient, or its induced representation.
-/

open Filter Topology
open scoped Topology

variable {X G L Γ : Type*} [TopologicalSpace X] [CompactSpace X] [Group G]
  [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [LieModule.IsNilpotent L L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [Group Γ]

/-- Equivariance of right translations in exponential coordinates. This is
an identity on the total space, independent of any observation or quotient. -/
structure ExponentialAction (R : RightTranslations G X) (expG : L → G)
    (ρ : Γ →* Module.End ℝ L) (a : Γ → Equiv.Perm X) : Prop where
  laws : RightTranslations.ExponentialLaws expG
  joint : Continuous (fun w : L × X ↦ R.act (expG w.1) w.2)
  covariance : ∀ k y x, R.act (expG (ρ k y)) (a k x) = a k (R.act (expG y) x)

namespace ExponentialAction

variable {R : RightTranslations G X} {expG : L → G} {ρ : Γ →* Module.End ℝ L}
    {a : Γ → Equiv.Perm X} {K : Subgroup Γ} {φ : X → ℝ}

/-- Every continuous invariant real observable has a stabilizer ideal.
Any vector approaching zero under elements of the subaction belongs to it.
Displacement nilpotence at any vector modulo this ideal implies fixedness there. -/
theorem invisible_ideal (D : ExponentialAction R expG ρ a)
    (hc : Continuous φ) (hi : ∀ k ∈ K, ∀ x, φ (a k x) = φ x) :
    ∃ I : LieIdeal ℝ L,
      (∀ z : L, z ∈ I ↔ ∀ t : ℝ, expG (t • z) ∈ R.stabilizer φ) ∧
      (∀ z : L, ∀ u : ℕ → K, Tendsto (fun n ↦ ρ (u n) z) atTop (𝓝 0) → z ∈ I) ∧
      ∀ k ∈ K, ∀ n : ℕ, ∀ z : L, ((ρ k - 1) ^ n) z ∈ I → ρ k z - z ∈ I := by
  obtain ⟨I, hm, hs⟩ := D.laws.stabilizer_ideal D.joint hc
  refine ⟨I, hm, ?_, fun k hk ↦ hs (ρ k) (a k) (hi k hk) (D.covariance k)⟩
  intro z u hu
  have d := D.laws.translations D.joint hc
  rw [hm]
  intro t
  have hlim : Tendsto (fun n ↦ t • ρ (u n) z) atTop (𝓝 0) := by
    simpa only [smul_zero] using hu.const_smul t
  have he (n : ℕ) : d.displacement (t • ρ (u n) z) = d.displacement (t • z) := by
    rw [← map_smul]
    exact d.displacement_invariant (ρ (u n)) (a (u n)) (hi _ (u n).property)
      (fun y x ↦ congrArg φ (D.covariance _ y x)) _
  have hl : Tendsto (fun _ : ℕ ↦ d.displacement (t • z)) atTop (𝓝 (d.displacement 0)) :=
    ((d.displacement_continuous.tendsto _).comp hlim).congr' (Eventually.of_forall he)
  have hz := tendsto_nhds_unique tendsto_const_nhds hl
  exact (d.displacement_zero_iff _).mp (hz.trans ((d.displacement_zero_iff 0).mpr d.zero))

/-- The Mautner step of the maximal quotient lemma. It is enough to know
that every sufficiently high displacement of a vector acts invisibly along
its full line. The exponent can depend on the element and the vector. -/
theorem fixes_displacements (D : ExponentialAction R expG ρ a)
    (hc : Continuous φ) (hi : ∀ k ∈ K, ∀ x, φ (a k x) = φ x)
    (hs : ∀ k ∈ K, ∀ z : L, ∃ n : ℕ,
      ∀ t : ℝ, expG (t • ((ρ k - 1) ^ n) z) ∈ R.stabilizer φ) :
    ∀ v ∈ displacementIdeal ρ K, expG v ∈ R.stabilizer φ := by
  obtain ⟨I, hm, _, hd⟩ := D.invisible_ideal hc hi
  have hle : displacementIdeal ρ K ≤ I := by
    apply displacementIdeal_le_iff.mpr
    intro k hk z
    obtain ⟨n, hn⟩ := hs k hk z
    exact hd k hk n z ((hm _).mpr hn)
  intro v hv
  simpa only [one_smul] using (hm v).mp (hle hv) 1

/-- The subaction acts unipotently modulo the strong ideal. If its
translations already lie in the closed orbit relation, so do translations
by the full displacement ideal. -/
theorem orbitRelated_of_strong (D : ExponentialAction R expG ρ a)
    (J : LieIdeal ℝ L) (hu : ∀ k ∈ K, ∀ z : L, ∃ n : ℕ, ((ρ k - 1) ^ n) z ∈ J)
    (hs : ∀ v ∈ J, ∀ x, OrbitRelated (fun k : K ↦ a k) x (R.act (expG v) x)) :
    ∀ v ∈ displacementIdeal ρ K, ∀ x,
      OrbitRelated (fun k : K ↦ a k) x (R.act (expG v) x) := by
  intro v hv x
  apply orbitRelated_iff_real.mpr
  intro f hf hi
  have hi' : ∀ k ∈ K, ∀ z, f (a k z) = f z := fun k hk ↦ hi ⟨k, hk⟩
  have hfix := D.fixes_displacements hf hi' (fun k hk z ↦ ?_) v hv
  · exact (RightTranslations.mem_stabilizer.mp hfix x).symm
  · obtain ⟨n, hn⟩ := hu k hk z
    exact ⟨n, fun t y ↦ ((hs _ (J.toSubmodule.smul_mem t hn) y).eq_of_invariant hf hi).symm⟩

/-- The continuous part of Theorem A(ii), assuming the strong direction
inclusion and the model fibers. This holds for arbitrary Hausdorff targets. -/
theorem maximal_quotient (D : ExponentialAction R expG ρ a)
    (J : LieIdeal ℝ L) (hu : ∀ k ∈ K, ∀ z : L, ∃ n : ℕ, ((ρ k - 1) ^ n) z ∈ J)
    (hs : ∀ v ∈ J, ∀ x, OrbitRelated (fun k : K ↦ a k) x (R.act (expG v) x))
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    {P : X → Y} (hp : IsQuotientMap P)
    (hf : ∀ x y, P x = P y → ∃ v ∈ displacementIdeal ρ K, R.act (expG v) x = y)
    {f : X → Z} (hc : Continuous f) (hi : ∀ k ∈ K, ∀ x, f (a k x) = f x) :
    ∃! g : Y → Z, Continuous g ∧ g ∘ P = f := by
  refine maximal_continuous (a := fun k : K ↦ a k) hp ?_ hc (fun k ↦ hi _ k.property)
  intro x y he
  obtain ⟨v, hv, rfl⟩ := hf x y he
  exact D.orbitRelated_of_strong J hu hs v hv x

end ExponentialAction

/-!
## A direct proof from the original lattice

It is enough to have a spanning, bracket-stable additive subgroup of lattice
logarithms. It is not necessary to assume that the projection of this group
to the quotient by an observable's invisible ideal is discrete.
-/

/-- The orbit of a basepoint covers the space. The exponential of every
vector of the spanning additive subgroup fixes that basepoint. -/
structure LogLattice (R : RightTranslations G X) (expG : L → G)
    (S : AddSubgroup L) (x₀ : X) : Prop where
  orbit : ∀ x, ∃ y, R.act (expG y) x₀ = x
  fixes : ∀ y ∈ S, R.act (expG y) x₀ = x₀
  spans : Submodule.span ℝ (S : Set L) = ⊤
  bracket : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ S

namespace ExponentialAction

variable {R : RightTranslations G X} {expG : L → G} {ρ : Γ →* Module.End ℝ L}
    {a : Γ → Equiv.Perm X} {K : Subgroup Γ} {φ : X → ℝ} {S : AddSubgroup L} {x₀ : X}

/-- The maximal displacement ideal is invisible for each invariant real
observable. Periodic vectors must be fixed in the original representation
only. No discrete set on a quotient by an unknown ideal is assumed. -/
theorem fixes_of_lattice (D : ExponentialAction R expG ρ a) (H : LogLattice R expG S x₀)
    (hm : ∀ k ∈ K, MapsTo (ρ k) (S : Set L) S)
    (hf : ∀ k ∈ K, ∀ n : ℕ, 0 < n → ∀ z : L, (ρ k ^ n) z = z → ρ k z = z)
    (hc : Continuous φ) (hi : ∀ k ∈ K, ∀ x, φ (a k x) = φ x) :
    ∀ v ∈ displacementIdeal ρ K, expG v ∈ R.stabilizer φ := by
  have d := D.laws.translations D.joint hc
  obtain ⟨I, hz, ha⟩ := exists_nullLine_ideal d.displacement_continuous
    (D.laws.add_invariance d) (D.laws.shear_invariance d)
  have hI : ∀ v ∈ I, expG v ∈ R.stabilizer φ := by
    apply (RightTranslations.nullIdeal_iff_stabilizer d I).mp
    intro v hv
    simpa only [one_smul] using (hz v).mp hv 1
  have hperiod (v : L) (hv : v ∈ S) (h : ∀ y : L, ⁅y, v⁆ ∈ I) :
      d.displacement v = d.displacement 0 := by
    rw [(d.displacement_zero_iff 0).mpr d.zero, d.displacement_zero_iff]
    exact RightTranslations.mem_stabilizer.mp
      (D.laws.central_period I hI x₀ H.orbit v (H.fixes _ (S.neg_mem hv)) h)
  have hle : displacementIdeal ρ K ≤ I := by
    apply displacementIdeal_le_iff.mpr
    intro k hk
    exact displacement_mem_of_lattice S H.spans H.bracket I d.displacement_continuous hz ha
      hperiod (ρ k) (d.displacement_invariant _ (a k) (hi k hk)
        (fun y x ↦ congrArg φ (D.covariance k y x)))
      ((Module.End.isUnit_iff _).mp ((Group.isUnit k).map ρ)).2 (hm k hk) (hf k hk)
  exact fun v hv ↦ hI v (hle hv)

/-- Every closed equivalence relation containing the orbits also contains
all translations by the displacement ideal. -/
theorem orbitRelated_of_lattice (D : ExponentialAction R expG ρ a)
    (H : LogLattice R expG S x₀)
    (hm : ∀ k ∈ K, MapsTo (ρ k) (S : Set L) S)
    (hf : ∀ k ∈ K, ∀ n : ℕ, 0 < n → ∀ z : L, (ρ k ^ n) z = z → ρ k z = z)
    (v : L) (hv : v ∈ displacementIdeal ρ K) (x : X) :
    OrbitRelated (fun k : K ↦ a k) x (R.act (expG v) x) := by
  apply orbitRelated_iff_real.mpr
  intro f hc hi
  exact (RightTranslations.mem_stabilizer.mp
    (D.fixes_of_lattice H hm hf hc (fun k hk ↦ hi ⟨k, hk⟩) v hv) x).symm

/-- The continuous factor theorem for a log lattice and the geometric
projection having the specified displacement cosets as fibers. The spectral
assumption concerns the complexification or another algebraically closed
extension of the original action. -/
theorem maximal_quotient_of_lattice {F : Type*} [Field F] [Algebra ℝ F]
    [CharZero F] [IsAlgClosed F] (D : ExponentialAction R expG ρ a)
    (H : LogLattice R expG S x₀)
    (hm : ∀ k ∈ K, MapsTo (ρ k) (S : Set L) S)
    (hρ : ∀ k ∈ K, NoTorsionEigenvalues ((ρ k).baseChange F))
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    {P : X → Y} (hp : IsQuotientMap P)
    (hf : ∀ x y, P x = P y → ∃ v ∈ displacementIdeal ρ K, R.act (expG v) x = y)
    {f : X → Z} (hc : Continuous f) (hi : ∀ k ∈ K, ∀ x, f (a k x) = f x) :
    ∃! g : Y → Z, Continuous g ∧ g ∘ P = f := by
  refine maximal_continuous (a := fun k : K ↦ a k) hp ?_ hc (fun k ↦ hi _ k.property)
  intro x y he
  obtain ⟨v, hv, rfl⟩ := hf x y he
  exact D.orbitRelated_of_lattice H hm
    (fun k hk _ hn _ hz ↦ fixed_of_noTorsion_baseChange (hρ k hk) hn hz) v hv x

/-- A semiconjugacy transports the model's displacement cosets into
classes of the closed orbit relation. -/
theorem fiber_related_of_lattice {F : Type*} [Field F] [Algebra ℝ F]
    [CharZero F] [IsAlgClosed F] (D : ExponentialAction R expG ρ a)
    (H : LogLattice R expG S x₀)
    (hm : ∀ k ∈ K, MapsTo (ρ k) (S : Set L) S)
    (hρ : ∀ k ∈ K, NoTorsionEigenvalues ((ρ k).baseChange F))
    {M Y : Type*} [TopologicalSpace M] {h : X → M} (hc : Continuous h) (ho : Surjective h)
    {α : Γ → M → M} (he : ∀ k ∈ K, Semiconj h (a k) (α k)) {q : M → Y}
    (hf : ∀ x y, q (h x) = q (h y) → ∃ v ∈ displacementIdeal ρ K, R.act (expG v) x = y)
    (u v : M) (huv : q u = q v) : OrbitRelated (fun k : K ↦ α k) u v := by
  obtain ⟨x, rfl⟩ := ho u
  obtain ⟨y, rfl⟩ := ho v
  obtain ⟨z, hz, rfl⟩ := hf x y huv
  exact (D.orbitRelated_of_lattice H hm
    (fun k hk _ hn _ hw ↦ fixed_of_noTorsion_baseChange (hρ k hk) hn hw) z hz x).map hc
      (fun k ↦ he k k.property)

open Manifold
open scoped ContDiff

/-- Smooth maximality after transport by a continuous marking. Smoothness
of the transported submersion is an input. The marking need not be smooth. -/
theorem maximal_smooth_of_lattice {F : Type*} [Field F] [Algebra ℝ F]
    [CharZero F] [IsAlgClosed F] (D : ExponentialAction R expG ρ a)
    (H : LogLattice R expG S x₀)
    (hm : ∀ k ∈ K, MapsTo (ρ k) (S : Set L) S)
    (hρ : ∀ k ∈ K, NoTorsionEigenvalues ((ρ k).baseChange F))
    {E₁ E₂ E₃ H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
    {I : ModelWithCorners ℝ E₁ H₁} {J : ModelWithCorners ℝ E₂ H₂}
    {P : ModelWithCorners ℝ E₃ H₃} [I.Boundaryless]
    {M N Z : Type*} [TopologicalSpace M] [ChartedSpace H₁ M]
    [TopologicalSpace N] [ChartedSpace H₂ N] [TopologicalSpace Z] [ChartedSpace H₃ Z] [T2Space Z]
    {h : X → M} (hc : Continuous h) (ho : Surjective h)
    {α : Γ → M → M} (he : ∀ k ∈ K, Semiconj h (a k) (α k)) {q : M → N}
    (hf : ∀ x y, q (h x) = q (h y) → ∃ v ∈ displacementIdeal ρ K, R.act (expG v) x = y)
    (hs : IsSubmersion I J ∞ q) (hq : Surjective q)
    {f : M → Z} (hsm : ContMDiff I P ∞ f) (hi : ∀ k ∈ K, ∀ u, f (α k u) = f u) :
    ∃! g : N → Z, ContMDiff J P ∞ g ∧ g ∘ q = f :=
  maximal_smooth hs hq (D.fiber_related_of_lattice H hm hρ hc ho he hf) hsm
    (fun k ↦ hi k k.property)

omit [CompactSpace X] in
/-- Every orbit pair belongs to a closed displacement coset. This direction
uses compactness of the rational cosets and requires no spectral condition. -/
theorem sameCoset_of_orbitRelated [T2Space X] (D : ExponentialAction R expG ρ a)
    (P : RightTranslations.ProductCongruence expG)
    (H : LogLattice R expG S x₀) (hm : ∀ k ∈ K, MapsTo (ρ k) (S : Set L) S)
    (hfix : ∀ k ∈ K, a k x₀ = x₀) {x y : X} (hxy : OrbitRelated (fun k : K ↦ a k) x y) :
    R.SameCoset expG (displacementIdeal ρ K) x y := by
  have hi := span_displacement_lattice S H.spans H.bracket hm
  have hc := D.laws.isCompact_cosets P D.joint S H.spans H.bracket hi H.orbit H.fixes
  apply hxy _ (D.laws.coset_equivalence P R _) hc.isClosed
  intro k x
  obtain ⟨u, rfl⟩ := H.orbit x
  obtain ⟨v, hv, hv'⟩ := D.laws.add _ u _ (sub_mem_displacementIdeal k.property u (ρ := ρ))
  rw [add_sub_cancel] at hv'
  refine ⟨v, hv, ?_⟩
  change R.act (expG v) (R.act (expG u) x₀) = a k (R.act (expG u) x₀)
  rw [← R.mul, ← hv', ← D.covariance, hfix k k.property]

/-- The smallest closed equivalence relation containing the subaction
orbits is precisely equality modulo the displacement ideal. -/
theorem orbitRelated_iff_sameCoset [T2Space X] (D : ExponentialAction R expG ρ a)
    (P : RightTranslations.ProductCongruence expG)
    (H : LogLattice R expG S x₀) (hm : ∀ k ∈ K, MapsTo (ρ k) (S : Set L) S)
    (hf : ∀ k ∈ K, ∀ n : ℕ, 0 < n → ∀ z : L, (ρ k ^ n) z = z → ρ k z = z)
    (hfix : ∀ k ∈ K, a k x₀ = x₀) {x y : X} :
    OrbitRelated (fun k : K ↦ a k) x y ↔ R.SameCoset expG (displacementIdeal ρ K) x y := by
  refine ⟨D.sameCoset_of_orbitRelated P H hm hfix, ?_⟩
  rintro ⟨v, hv, rfl⟩
  exact D.orbitRelated_of_lattice H hm hf v hv x

end ExponentialAction

end SmoothDynamics.RankOne

namespace SmoothDynamics.RankOne.ExponentialAction

variable {X G L Γ A ι : Type*} [TopologicalSpace X] [CompactSpace X] [Group G]
  [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [LieModule.IsNilpotent L L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [CommGroup Γ] [Group A]
  {R : RightTranslations G X} {expG : L → G} {ρ : Γ →* Module.End ℝ L}
  {a : Γ →* Equiv.Perm X} {K : Subgroup Γ} {S : AddSubgroup L} {x₀ : X}

/-- For a closed equivalence relation the identifications for generic
elements suffice to identify every displacement coset. -/
theorem related_of_generic_lattice (D : ExponentialAction R expG ρ a)
    (H : LogLattice R expG S x₀) (hm : ∀ k ∈ K, MapsTo (ρ k) (S : Set L) S)
    (hf : ∀ k ∈ K, ∀ n : ℕ, 0 < n → ∀ z : L, (ρ k ^ n) z = z → ρ k z = z)
    {s : Finset ι} {χ : ι → Γ →* A}
    (hw : ∀ i ∈ s, ∀ g ∈ K, ∀ d : ℕ, 0 < d → χ i g ^ d = 1 → χ i g = 1)
    {r : X → X → Prop} (hr : Equivalence r) (hc : IsClosed {p : X × X | r p.1 p.2})
    (ha : ∀ b, GenericDirection ρ K s χ b → ∀ x, r x (a b x))
    (v : L) (hv : v ∈ displacementIdeal ρ K) (x : X) :
    r x (R.act (expG v) x) :=
  D.orbitRelated_of_lattice H hm hf v hv x r hr hc
    (fun k ↦ related_of_generic hf hw a hr ha k k.property)

end SmoothDynamics.RankOne.ExponentialAction

namespace SmoothDynamics.RankOne.RightTranslations.TwoStep

/-!
## The two-step case from compactness

The two-step group law and compactness supply a spanning group of lattice
logarithms. A finitely generated acting group permits a single finite-index
restriction for all subgroups at once.
-/

variable {X G L Γ : Type*} [Group G] [LieRing L] [LieAlgebra ℝ L] [CommGroup Γ]
    {R : RightTranslations G X} {expG : L → G} {ρ : Γ →* Module.End ℝ L}
    {a : Γ → Equiv.Perm X} {x₀ : X}

theorem maps_lattice (T : TwoStep expG) (hρ : PreservesLieBracket ρ)
    (hfix : ∀ g, a g x₀ = x₀)
    (he : ∀ g y x, R.act (expG (ρ g y)) (a g x) = a g (R.act (expG y) x))
    (g : Γ) : MapsTo (ρ g) (T.lattice R x₀ : Set L) (T.lattice R x₀) := by
  have hp (k : Γ) (z : L) (hz : z ∈ R.periods expG x₀) :
      ρ k z ∈ R.periods expG x₀ := by
    have h := he k z x₀
    rw [hfix, show R.act (expG z) x₀ = x₀ from hz, hfix] at h
    exact h
  intro u hu
  refine ⟨hp g u hu.1, ?_⟩
  intro v hv
  have h := hp g _ (hu.2 _ (hp g⁻¹ v hv))
  have hcomp : ρ g (ρ g⁻¹ v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rwa [map_smul, hρ, hcomp] at h

variable [TopologicalSpace X] [CompactSpace X] [FiniteDimensional ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]

/-- A compact quotient in two-step exponential coordinates automatically
provides the logarithmic lattice needed for the displacement argument. -/
theorem logLattice (T : TwoStep expG)
    (hq : Topology.IsQuotientMap (fun x : L ↦ R.act (expG x) x₀)) :
    LogLattice R expG (T.lattice R x₀) x₀ where
  orbit := hq.surjective
  fixes _ h := h.1
  spans := T.lattice_spans hq
  bracket _ hu _ hv := T.bracket_mem_lattice hu hv

/-- In a compact two-step model, a single finite-index restriction makes
the displacement cosets invisible for every subgroup. No choice of
lattice, rationality hypothesis, or spectral input is required. -/
theorem exists_power_orbitRelated [Group.FG Γ]
    (T : TwoStep expG) (hq : Topology.IsQuotientMap (fun x : L ↦ R.act (expG x) x₀))
    (hj : Continuous (fun w : L × X ↦ R.act (expG w.1) w.2))
    (hρ : PreservesLieBracket ρ) (hfix : ∀ g, a g x₀ = x₀)
    (he : ∀ g y x, R.act (expG (ρ g y)) (a g x) = a g (R.act (expG y) x)) :
    ∃ m : ℕ, 0 < m ∧ (powMonoidHom (α := Γ) m).range.FiniteIndex ∧
      ∀ K ≤ (powMonoidHom (α := Γ) m).range, ∀ v ∈ displacementIdeal ρ K, ∀ x,
        OrbitRelated (fun k : K ↦ a k) x (R.act (expG v) x) := by
  have : LieModule.IsNilpotent L L := T.nilpotent
  have D : ExponentialAction R expG ρ a := ⟨T.laws, hj, he⟩
  obtain ⟨m, hm, hi, ht⟩ := exists_power_noTorsion_baseChange (AlgebraicClosure ℝ) ρ
  refine ⟨m, hm, hi, ?_⟩
  intro K hK
  exact D.orbitRelated_of_lattice (T.logLattice hq) (fun g _ ↦ T.maps_lattice hρ hfix he g)
    (fun g hg _ hn _ hz ↦ fixed_of_noTorsion_baseChange (ht g (hK hg)) hn hz)

/-- The reverse inclusion holds even before removing torsion. Each
subgroup orbit is contained in a closed displacement coset. -/
theorem sameCoset_of_orbitRelated [T2Space X]
    (T : TwoStep expG) (hq : Topology.IsQuotientMap (fun x : L ↦ R.act (expG x) x₀))
    (hj : Continuous (fun w : L × X ↦ R.act (expG w.1) w.2))
    (hρ : PreservesLieBracket ρ) (hfix : ∀ g, a g x₀ = x₀)
    (he : ∀ g y x, R.act (expG (ρ g y)) (a g x) = a g (R.act (expG y) x))
    (K : Subgroup Γ) {x y : X} (hxy : OrbitRelated (fun k : K ↦ a k) x y) :
    R.SameCoset expG (displacementIdeal ρ K) x y := by
  have : LieModule.IsNilpotent L L := T.nilpotent
  have D : ExponentialAction R expG ρ a := ⟨T.laws, hj, he⟩
  exact D.sameCoset_of_orbitRelated T.productCongruence (T.logLattice hq)
    (fun k _ ↦ T.maps_lattice hρ hfix he k) (fun k _ ↦ hfix k) hxy

/-- The closed orbit relation equals the displacement coset relation,
simultaneously for all subgroups of a single finite-index power subgroup
of a finitely generated abelian action on a compact two-step model. -/
theorem exists_power_orbitRelated_iff [Group.FG Γ] [T2Space X]
    (T : TwoStep expG) (hq : Topology.IsQuotientMap (fun x : L ↦ R.act (expG x) x₀))
    (hj : Continuous (fun w : L × X ↦ R.act (expG w.1) w.2))
    (hρ : PreservesLieBracket ρ) (hfix : ∀ g, a g x₀ = x₀)
    (he : ∀ g y x, R.act (expG (ρ g y)) (a g x) = a g (R.act (expG y) x)) :
    ∃ m : ℕ, 0 < m ∧ (powMonoidHom (α := Γ) m).range.FiniteIndex ∧
      ∀ K ≤ (powMonoidHom (α := Γ) m).range, ∀ x y,
        OrbitRelated (fun k : K ↦ a k) x y ↔ R.SameCoset expG (displacementIdeal ρ K) x y := by
  obtain ⟨m, hm, hi, hd⟩ := T.exists_power_orbitRelated hq hj hρ hfix he
  refine ⟨m, hm, hi, fun K hK x y ↦ ⟨T.sameCoset_of_orbitRelated hq hj hρ hfix he K, ?_⟩⟩
  rintro ⟨v, hv, rfl⟩
  exact hd K hK v hv x

end SmoothDynamics.RankOne.RightTranslations.TwoStep
