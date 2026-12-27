# Research projects in smooth dynamics

The [core library](../SmoothDynamics.lean) builds with mathlib alone. The
[ergodic layer](../SmoothDynamicsErgodic/README.md) uses the Lake project in
[test](../test/lakefile.toml). Each application below has its own build and
audit. Follow the manifest or the pinned sources of the application when
reproducing a result.

## Invariant graphs

[Manuscript](https://jiesongzhang.github.io/jzm/2612.0001/) · [Lean record](https://jiesongzhang.github.io/jzl/2612.0003/) · [Development history](https://github.com/jiesongzhang/lean4-smooth-dynamics/pull/2)

The two extensions share the source tree at
[8c8a9c7](https://github.com/jiesongzhang/lean4-smooth-dynamics/tree/8c8a9c7b2d473d8757156da2dd1783ff8fc22b87/extensions).
Both use paths relative to that checkout. A separate worktree keeps their
version of the library and its dependencies together. Run from a full clone
of this repository.

```sh
git worktree add --detach ../nnip-8c8a9c7 8c8a9c7b2d473d8757156da2dd1783ff8fc22b87
cd ../nnip-8c8a9c7/extensions/pesin
```

| Start here | Result and assumptions |
| --- | --- |
| [Theorem A](https://github.com/jiesongzhang/lean4-smooth-dynamics/blob/8c8a9c7b2d473d8757156da2dd1783ff8fc22b87/extensions/pesin/PesinBridge/TheoremA.lean) | Fast-leaf saturation or a dimension gain for a section over a connected base, under the stated spectral gap. |
| [Theorem C](https://github.com/jiesongzhang/lean4-smooth-dynamics/blob/8c8a9c7b2d473d8757156da2dd1783ff8fc22b87/extensions/pesin/PesinBridge/TheoremC.lean) | The intrinsic oscillation bounds use a selected vertical rate. |
| [Theorem B](https://github.com/jiesongzhang/lean4-smooth-dynamics/blob/8c8a9c7b2d473d8757156da2dd1783ff8fc22b87/extensions/ly-graphs/TheoremB.lean) | Requires geometric flags and projection comparisons. The exact form also assumes local dimension identities. |
| [Center graphs](https://github.com/jiesongzhang/lean4-smooth-dynamics/blob/8c8a9c7b2d473d8757156da2dd1783ff8fc22b87/extensions/pesin/PesinBridge/DCenter.lean) | Theorem D uses a typical patch, fiber charts and slope comparisons. |

Follow the [Pesin build and replay instructions](https://github.com/jiesongzhang/lean4-smooth-dynamics/blob/8c8a9c7b2d473d8757156da2dd1783ff8fc22b87/extensions/pesin/README.md#build-and-verification)
first. The [flag application](https://github.com/jiesongzhang/lean4-smooth-dynamics/blob/8c8a9c7b2d473d8757156da2dd1783ff8fc22b87/extensions/ly-graphs/README.md#reproduction)
then checks against its own pinned Ledrappier–Young sources.
The root workflow covers only the core. The extensions have separate
[Pesin logs](https://github.com/jiesongzhang/lean4-smooth-dynamics/tree/8c8a9c7b2d473d8757156da2dd1783ff8fc22b87/extensions/pesin/verification)
and [flag comparison log](https://github.com/jiesongzhang/lean4-smooth-dynamics/blob/8c8a9c7b2d473d8757156da2dd1783ff8fc22b87/extensions/ly-graphs/verification/check.txt).

## Independent repositories

| Project | Import and entry point |
| --- | --- |
| [Ledrappier–Young](https://github.com/jiesongzhang/lean4-ledrappier-young) | [`LedrappierYoung`](https://github.com/jiesongzhang/lean4-ledrappier-young/blob/main/LedrappierYoung.lean) for the entropy and conditional dimension formulas. The optional [two-rate module](../SmoothDynamicsErgodic/LedrappierYoung.lean) in this library treats a specific observation model. |
| [Anosov mixing and rigidity](https://github.com/jiesongzhang/lean4-anosov-transitivity) | [`OneSided.DirectMixing`](https://github.com/jiesongzhang/lean4-anosov-transitivity/blob/main/OneSided/DirectMixing.lean) for mixing under explicit leaf geometry. |
| [Holomorphic expanding maps](https://github.com/jiesongzhang/HolomorphicExpanding) | [`HolomorphicExpanding`](https://github.com/jiesongzhang/HolomorphicExpanding/blob/main/HolomorphicExpanding.lean) for the classification. This independent project uses its own dependencies. |

[Browse the versioned Lean records](https://jiesongzhang.github.io/lean.html)
