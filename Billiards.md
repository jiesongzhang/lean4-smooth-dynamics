# Universal computation in smooth strictly convex billiards

[Manuscript JZM:2701.0002v1](https://jiesongzhang.github.io/jzm/2701.0002v1/) · [PDF](https://jiesongzhang.github.io/JZM-2701.0002v1.pdf)

**Partial formalization in Lean 4.36.0 and Mathlib v4.36.0.** The
geometric universality and zero-entropy theorems have proofs with no
optical or machine-theoretic assumptions left over. The effective launch
map is included. Two computability claims in the paper still need to be
connected to the specific optical solutions. They concern the boundary
of the table and the return time on all branches.

## Start here

The statements in [Main.lean](Billiards/Main.lean) assemble the results.
All names below are relative to `Billiards`. The ambient plane is
`EuclideanSpace ℝ (Fin 2)`, with its standard orthonormal frame.

| Manuscript | Lean statements | Scope |
| --- | --- | --- |
| Theorem A | [`one_table`](Billiards/Joined.lean), [`Entropy.same_table_dynamics`](Billiards/EntropyOneTable.lean), [`finite_input_dynamics`](Billiards/Main.lean) | One smooth positive-curvature oval and one interior dyadic rectangle. A single computable, injective dyadic input map works for reachability and periodicity. |
| Theorem B | [`geometric_realization`](Billiards/Geometric.lean), [`rules_and_entropy`](Billiards/Main.lean), [`RuleData`](Billiards/RuleData.lean) | One embedding for all reversible rules with the given alphabet and states. Exact first return, quadratic reflection count, uniform transversality and locally constant return time bounded away from zero. |
| Theorem C | [`CollisionData`](Billiards/Quantitative.lean), [`Entropy.BeamChain.canonical_suspension`](Billiards/EntropyDynamical.lean) | Quantitative separated-set bound, zero entropy of the collision map on the coded closure and zero entropy of the suspension with the geometric roof. |
| §7 | [`Optics.Gevrey.plane_tables`](Billiards/OpticsGevreyTable.lean), [`AnalyticObstruction.AnalyticBoundary.discrete_motion`](Billiards/RestartAnalytic.lean) | Simultaneous Gevrey regularity for a different schedule. Discreteness of analytic returns with finitely many prescribed transverse directions. |

### Machine, encoding and return

The universal program type is Mathlib's `Nat.Partrec.Code`. Halting means
that `(Nat.Partrec.Code.eval p n).Dom` holds. A second interface accepts
finite instruction tables, a designated state and a finite tape. The
[interpreter](Billiards/RestartInterpreter.lean) compiles reaching that
state to halting. The [reversible machine](Billiards/RestartWords.lean)
computes forward, records history, undoes the computation and restarts.
Its head position is absolute. The first-return identity is step by step
for this reversible machine, while the reduction for an arbitrary input
program preserves halting.

A height code `(m,k)` represents the exact number `m / 2^k`. These
nonnegative dyadics already suffice for the [two undecidability
reductions](Billiards/Undecidability.lean). State, head and tape digits
determine the input independently of future machine states. The topology
on the full configuration space is the product topology on the two-sided
tape with discrete state and head labels. [Serialization](Billiards/Serialization.lean)
computes the height exactly from a finite record containing the tape
window, state and head data. The embedding is chosen before the reversible
local instruction table. The source and target beams are closed intervals
separated from all other intervals on their respective sides.

The [finite-flight relation](Billiards/RestartFlowMotion.lean) records
straight legs and specular impacts, with the outgoing velocity at an
impact. The total Lean function for motion has a default value outside
its domain of definition. The predicate `ValidFlight` ensures that the
motion follows this relation at **every** nonnegative time on each
encoded trajectory. The [first return](Billiards/RestartFlowInstalled.lean)
excludes every earlier crossing of the open position segment, in either
direction. The target rectangle tests position alone. Periodicity
requires a simultaneous return of position and velocity.

The [vertical diameter test](Billiards/EntropyUniversal.lean) is a
third test on those same inputs. Nonhalting is equivalent to the
omega-limit set **containing** the entire vertical two-periodic orbit.
The statement leaves room for other limit points. Even a semidecision
procedure agreeing with this containment test on the encoded dyadics
would enumerate the complement of the halting problem.

### From local optics to one closed curve

* [OpticsTheorem](Billiards/OpticsTheorem.lean) supplies the paired
  optical solutions using a uniform complex contraction, a semi-infinite
  reference chain and analytic ODE estimates. The cap radius can be taken
  dyadic. The depth is chosen after bounding the optical errors.
* [Paired](Billiards/Paired.lean) inserts both families of local errors.
  The packing bound on interval widths gives a summable majorant for
  every order of differentiation. This also controls accumulation points
  of the prescribed arcs.
* The formal proof uses a **different completion of the four arcs** from
  the support-function smoothing in §4 of the manuscript. The graphs
  extend to strictly convex functions of one variable. Exponentiating
  each graph plus a signed transverse coordinate gives a function with
  positive second derivative in every nonzero direction. A smooth maximum
  preserves that property and agrees exactly with the dominant term off a
  narrow transition strip. The level one set retains the prescribed arcs.
  See [Extension](Billiards/Extension.lean), [Field](Billiards/Field.lean)
  and [Completion](Billiards/Completion.lean).
* The origin lies inside this compact strictly convex body. Radial
  transversality gives a smooth periodic parametrization. Differentiating
  the level equation twice gives strict positivity of the curvature with
  respect to the outward normal convention in [Curvature](Billiards/Curvature.lean).

### The coded collision set

The phase point at each impact consists of a position and an outgoing
velocity. The set in `CollisionData` is the closure of impacts throughout
the coded blocks, including the intermediate cap reflections. The bound
on the logarithm of the separated-set count is of order `n^(1/3)` at
each fixed positive scale. The quantity [sepNumber](Billiards/EntropyEuclidean.lean)
uses the Euclidean product distance in the paper. Its comparison to the
maximum metric is part of the proof. There is no entropy assertion for
the entire billiard table.

The [suspension](Billiards/EntropyDynamical.lean) uses the distance
to the next impact as its roof. This flight length lies between 1/2
and 4 on the compact invariant set. The proof gives a continuous
time-one map on a compact metric space, a base section, the prescribed
first-return time on the section, and orbit segments covering the
suspension. Entropy is Mathlib's `Dynamics.coverEntropy`.

### Two regularity results

In [the Gevrey construction](Billiards/OpticsGevreyTable.lean), a
single parametrization has coordinate estimates of every order
`s > 1` on each compact parameter interval. This construction replaces
the quadratic schedule by a much longer one involving `2^(level^2)`.
The collision count and entropy statements for the original schedule
are kept separate.

The [analytic obstruction](Billiards/RestartAnalytic.lean) assumes
local signed analytic defining functions with nonvanishing differential.
Fix a straight section and finitely many transverse unit velocities.
Among the launches with those velocities, the launches whose first
positive return velocity is also in the prescribed set form a discrete
set. For a nontrivial alphabet, `impossible` already excludes an
injective encoding on finite tapes that is continuous at the blank
tape and takes values in this set. The obstruction leaves other
observation schemes open. The application
[`PhysicalTable.not_analytic`](Billiards/Main.lean) uses one nonempty
beam in the smooth installation.

## Effective content and remaining work

A numerical name for a family of reals is one program that accepts a
discrete index and a requested error exponent *n* and returns a signed
dyadic within 2⁻ⁿ. [`SmoothName`](Billiards/Oracle.lean) consists of a
computable input-precision function and an evaluator uniform in the
derivative order, requested precision and dyadic approximation to the
argument. This representation distinguishes the computable launch data
from the harder question of computing the whole curve.

1. [Rational optics](Billiards/OpticsRationalField.lean) gives rational
   approximants to the finite and limiting slope fields at rational
   inputs, with proved error bounds. In [the ODE calculation](Billiards/EffectiveODE.lean),
   `Optics.Window.solution_names` uses a rounded Euler scheme to turn a
   grid algorithm for a slope field and names for the window data into
   names for the ODE solution. The grid algorithm needs to work only
   inside the optical box. [The rational arithmetic and sweep
   computation](Billiards/ComputedSweep.lean) provide this algorithm
   for the actual finite and limiting optical fields. The results
   `Optics.Rational.computable_pair` and `Optics.Rational.computable_reference`
   assume a fixed rational radius, numerical window data and a named
   observation parameter in the open interval (−2, 2). In the finite
   case the depth may vary by primitive recursion.
   [`Optics.Frame.Reference.evaluate`](Billiards/ReferenceClock.lean)
   obtains the reference values at the two offsets using a single
   diagonal beam with known initial point (−1, 1). Thus numerical
   offsets and widths suffice for the whole normalized window.
2. [The cutoff](Billiards/EffectiveCutoff.lean)
   is evaluated using reciprocal search, exponentiation and certified
   Riemann sums, including at its flat endpoints.
3. [`Gluing.OnDisks.effective`](Billiards/PatchEvaluation.lean) turns
   uniform samples of the individual masked corrections, listed by
   scale and padded with zeros, into a smooth name for the infinite
   sum. The [tail estimate](Billiards/Modulus.lean) and the [derivative
   sampler](Billiards/Jet.lean) are uniform in the derivative order.
4. [`Optics.Gevrey.Seal.effective_install`](Billiards/EffectiveSeal.lean) treats the
   **Gevrey completion** with the longer collision schedule. Given names
   for the section scale and cap radius and local value algorithms for
   the two prepared Gevrey side graphs, it yields a regular periodic
   parametrization with smooth names for both coordinates. [Local
   differences](Billiards/WallSamples.lean) recover slopes without
   querying outside the strip. [Radial search](Billiards/EffectiveRadial.lean)
   uses strict inequalities, so it need not decide equality of real numbers.
5. [`Flow.Family.computable_time`](Billiards/FlightNames.lean) adds
   the lengths along the polygon at a single endpoint of each beam.
   [`Entropy.BeamChain.clock_from_vertices`](Billiards/CountNames.lean) computes
   the number of legs from the two head indices.
   [`Optics.Rational.optical_time`](Billiards/VertexClock.lean) computes
   the duration directly from the two side points in the optical box
   for a fixed rational radius and primitive recursive depth. The
   intermediate cap vertices are obtained by the same rational sweep.
   `window_time` specializes this computation to the initial point of
   a numerical window. For an installed family,
   [`Entropy.BeamChain.clock_from_endpoints`](Billiards/InstalledClock.lean)
   computes the actual return time from names of these two side points,
   their identification with the beam endpoints and computable head
   indices before and after the transition. It only requires the depth
   to be computable, by treating it as an extra numerical input.
   [`Entropy.BeamChain.clock_from_offsets`](Billiards/ReferenceClock.lean)
   reduces the numerical endpoint input further to the two beam
   offsets when the side points agree there with the reference graphs.
   [`Entropy.BeamChain.matched_names`](Billiards/BranchNumerics.lean)
   computes offsets and widths from numerical access to the state,
   head and tape before and after a transition. Both use the length of
   the old prefix. `Readable.initial` gives such access for the universal
   inputs and `Readable.after` propagates it through one finite
   instruction. The theorem `clock_from_tapes` therefore needs only
   numerical access to the incoming configurations.

**What remains.** The geometric construction chooses local solutions,
patches them and closes the oval. Its existence theorems discard some
data needed by the numerical arguments. One must retain the reference
identities at the installed beam endpoints and implement the finite
queries with the original tape oracle. The discrete family result
above does not quantify over tape oracles. For the boundary one must supply
uniform samples of the masked corrections and propagate the smooth
bounds through the completion for the quadratic schedule. The
simultaneous Gevrey estimates above use the longer schedule. The
formalization does not yet provide a single witness carrying the full
collection of geometric and computability conclusions in the paper.

## Reproduction

Use the pinned toolchain and dependency manifest on this branch.

```sh
lake exe cache get
lake build Billiards
lake env lean -DwarningAsError=true test/BilliardsAudit.lean
```

The [umbrella module](Billiards.lean) prints the axiom dependencies of the
principal results. The [audit](test/BilliardsAudit.lean) checks declarations
by source module, including private and generated declarations, and allows
only `propext`, `Classical.choice` and `Quot.sound`. For kernel
replay of both libraries, run `lake build` followed by `bash test/replay.sh`.
