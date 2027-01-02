# Universal computation in smooth strictly convex billiards

[Manuscript JZM:2701.0002v1](https://jiesongzhang.github.io/jzm/2701.0002v1/) · [PDF](https://jiesongzhang.github.io/JZM-2701.0002v1.pdf)

This branch contains a partial formalization in Lean 4.36.0. The new library
is independent of the existing SmoothDynamics modules. To check it, run

```sh
lake exe cache get
lake build Billiards
```

Work in progress. The existence of a computable smooth convex billiard
implementing a universal machine has not been verified in Lean.
