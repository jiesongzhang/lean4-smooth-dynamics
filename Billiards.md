# Universal computation in smooth strictly convex billiards

[Manuscript JZM:2701.0002v1](https://jiesongzhang.github.io/jzm/2701.0002v1/) · [PDF](https://jiesongzhang.github.io/JZM-2701.0002v1.pdf)

**Partial formalization in Lean 4.36.0 and Mathlib v4.36.0.**
This directory is a separate library in the smooth dynamics project.
The scope of each result is given by its Lean statement. In particular,
the effective construction of the entire boundary in §4 remains open in
this development.

## Reading the statements

All names below are relative to `Billiards`. The geometric results use a
single Euclidean plane, `EuclideanSpace ℝ (Fin 2)`, with orthonormal
coordinate axes. Start with the following files.

| Question | Main declarations |
| --- | --- |
| Which machine is being simulated? | [RestartEffective](Billiards/RestartEffective.lean), [RestartInterpreter](Billiards/RestartInterpreter.lean) and [Compiler](Billiards/Compiler.lean) |
| What numbers specify the initial conditions? | [Dyadic](Billiards/Dyadic.lean), [Serialization](Billiards/Serialization.lean) and [Universal](Billiards/Universal.lean) |
| What constitutes an actual billiard flight? | [RestartFlowMotion](Billiards/RestartFlowMotion.lean) and [RestartFlowInstalled](Billiards/RestartFlowInstalled.lean) |
| What is proved about the geometry? | [Table](Billiards/Table.lean), [PhysicalTable](Billiards/PhysicalTable.lean) and [Oval](Billiards/Oval.lean) |
| Where are the main quantifiers and the reductions? | [Undecidability](Billiards/Undecidability.lean), [Geometric](Billiards/Geometric.lean) and [Joined](Billiards/Joined.lean) |
| Which set has zero entropy? | [Entropy](Billiards/Entropy.lean) and [Joined](Billiards/Joined.lean) |

### Machine, encoding and return

The universal program type is Mathlib's `Nat.Partrec.Code`. Halting means
that `(Nat.Partrec.Code.eval p n).Dom` holds. The finite-table interface
uses a list of transition rows, a designated state and two lists describing
the finite tape. Reaching the designated state can be compiled into this
halting problem. The fixed reversible machine computes forward, records
history, undoes the computation and restarts. Its head position is absolute.

A height code `(m,k)` represents the exact number `m / 2^k`. State, head and
tape digits determine the input independently of future machine states.
The topology on the full configuration space is the product topology on
the two-sided tape with discrete state and head labels. The embedding is
chosen before the reversible local instruction table. For each branch, the
source and target are closed intervals separated from other intervals on
their respective sides.

`Flow.At` is a finite history of straight legs and specular impacts, with
the outgoing velocity used at an impact. The total Lean function used for
motion has a default value off its domain of definition. The predicate
`ValidFlight` rules out reliance on this default at **every** nonnegative
time on an encoded trajectory. Uniqueness follows from the open chord
condition. The first-return test is on the whole position segment in
either direction. The target rectangle tests position alone. Periodicity
requires a simultaneous return of position and velocity.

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
each fixed positive scale. The Lean product metric uses the maximum of
the two Euclidean distances. The Euclidean product distance is between
this distance and twice this distance, so changing scale gives the
estimate in the paper. There is no entropy assertion for the entire
billiard table.

## Effective content and remaining work

The computable launch map, undecidability reduction, and numerical
representation of the boundary are distinct statements. An existentially
chosen real parameter or a smooth function does not by itself supply a
program for evaluating it.

[Modulus](Billiards/Modulus.lean) gives a uniform truncation estimate
for the series of corrections at each derivative order. The algorithms
in [Jet](Billiards/Jet.lean) and [Oracle](Billiards/Oracle.lean) use
signed dyadics and a finite table of differences. They require an
algorithm for values and an effective growth bound. Evaluating the
reference graphs, the paired solutions and the completed periodic
parametrization with certified precision for the particular construction
still requires additional proofs. Similarly, local constancy of the return
time does not imply uniform computability over the infinitely many branches.
The existence theorems about the geometry should be read with this
distinction in mind.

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
only `propext`, `Classical.choice` and `Quot.sound`. For independent kernel
replay of both libraries, run `lake build` followed by `bash test/replay.sh`.
