# 光滑动力系统的 Lean 4 引理库

[English](README.md) · [可运行的例子](test/Examples.lean) · [公理检查](test/Axioms.lean)

项目直接依赖 mathlib，版本固定为 Lean 和 mathlib 4.36.0。每个模块可以单独导入。
在已安装 Git 和 elan 的电脑上，进入项目根目录后运行以下命令。

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true test/Examples.lean
lake env lean -DwarningAsError=true test/Axioms.lean
```

另可在 Bash 或 Git Bash 运行 `bash test/replay.sh`，逐个模块用 Lean 内核复核。

使用 `import SmoothDynamics` 可以导入全部结果。只做条件测度时可以单独写
`import SmoothDynamics.ConditionalPlaques`。各模块的定理都放在同名子命名空间中。

## 从不变图问题出发

设 $\pi\circ F=f\circ\pi$，$\pi\circ\Phi=\mathrm{id}$，$\nu=\Phi_*m$。
考虑选定的快方向及其部分熵。下面六个模块分别处理证明中的独立步骤。

| 模块 | 能直接使用的结论 | 应用时还需验证的条件 |
|---|---|---|
| FastLeaves | 严格对数上极限与指数收缩等价，快关系可测，投影保持快关系 | 逆动力连续给出 Fσ 性质。浸入流形与内蕴距离还需几何论证 |
| QuotientFlags | 分档满射，重数相加，垂直上界以上的快空间同构 | 线性满射、分解、双向滤过相容及核的上界 |
| GrowthTransport | 用两个时间方向的次指数控制推出分档投影等式 | 源空间纯指数增长，目标空间的极值指数刻画，随时间变化的投影估计 |
| ConditionalPlaques | 条件测度集中在自己的标签纤维上且几乎处处以中心为支撑点，相对邻域有正质量 | 标签可测，局部投影落入指定底盘，盘上标签局部不变 |
| BallVolume | 从局部坐标推出统一的 $m(B(x,r))\le Cr^d$ | 紧致性，局部 Lipschitz 坐标，坐标推前测度的密度控制 |
| GraphDimension | 正外测度集上的图维数下界，逐点 Hölder 正则性的障碍 | 推前映射几乎处处可测，增维须另证 |

例如，若已知 $\underline{\dim}_H\nu\ge d+\eta$，其中 $d=\dim_H M$ 有限且 $\eta>0$，
则对每个固定的 $r>d/(d+\eta)$，截面在 $m$ 几乎处处没有 $r$ 阶逐点 Hölder 估计。
这里允许估计常数和邻域半径依赖于点。取 $r=1$ 即排除逐点 Lipschitz 估计。

## 证明边界

证明由 OpenAI Codex 辅助编写。公理检查的允许列表为 `propext`、`Classical.choice` 和
`Quot.sound`。请另行阅读定理前提。库中没有断言已完成 Pesin 流形定理、
Ledrappier–Young 公式或等熵时的刚性定理。欢迎提交独立可复用的引理和对定理表述的审查。

## 开源许可

本库采用 [Apache-2.0](LICENSE) 许可。
