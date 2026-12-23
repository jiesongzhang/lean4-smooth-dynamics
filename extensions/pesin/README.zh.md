# 非一致非分形不变原理的 Pesin 快叶与部分熵

这是针对 [A nonuniform non-fractal invariance principle](https://jiesongzhang.github.io/jzm/2612.0001/) 的独立 Lean 4 工程。论文原工程中定义快集的三个模块保持原样。入口为 `import PesinBridge`。

## 可以直接调用的结论

**任意正谱隙**　见 [Global.lean](PesinBridge/Global.lean) 中的 `InvariantGraphs.fastLeaf_off_spectrum`。设 $F$ 为紧连通无边界光滑黎曼流形上的 $C^{1+\beta}$ 微分同胚，$0<\beta\leq 1$，$\mu$ 为遍历不变概率。固定 $\tau>0$，假设几乎处处 $\tau$ 不在 Lyapunov 谱中，且有指数大于 $\tau$。则存在正整数 $d_u$，使得对几乎每个 $x$ 都存在以 $x$ 为中心、定义在 $\mathbb R^{d_u}$ 上的 $C^{1+\beta}$ 单射浸入 $P_x$，且

$$
\operatorname{range} P_x
=\left\{y:\limsup_{n\to\infty}\frac{1}{n}\log d(F^{-n}x,F^{-n}y)<-\tau\right\}.
$$

该定理没有指数混合、SRB 或纤维指数符号假设。严格不等号很重要。每个固定阈值有自己的满测集。若已知 $a$ 是严格大于 $\sigma$ 的最小指数且 $\sigma<\tau<a$，可直接用 `fastLeaf_gap`。在最小正指数以下，[Paper.lean](PesinBridge/Paper.lean) 中的 `fastLeaf_first_gap` 在**同一个**满测集上同时处理全部 $0\leq\tau<a$。

**同一满测集上的所有阈值**　[Uniform.lean](PesinBridge/Uniform.lean) 中的 `fastLeaf_gap_uniform` 假设 $a$ 几乎处处是严格大于 $\sigma$ 的最小指数。一次删去零测集后，对每个中心，同一参数化的像同时等于所有 $\max(0,\sigma)<t<a$ 对应的快集。给定其中一个参考阈值 $\tau$，`FastDisk` 还记录了局部坐标与切空间条件。切向量属于中心处的导数像，当且仅当存在 $r>\tau$ 和常数 $B$，使所有充分大的 $n$ 满足 $\|D F^{-n}_z v\|\le B e^{-rn}$。

**整条快叶的投影**　[Entire.lean](PesinBridge/Entire.lean) 中的 `bijective_fast_projection` 假设基底和总空间为紧连通无边界光滑黎曼流形，分别以有限维实欧氏空间建模。设 $f,F$ 为 $C^{1+\alpha}$ 和 $C^{1+\beta}$ 微分同胚，$\pi$ 光滑、导数处处满射且纤维维数为正。设 $\mu$ 为 $f$ 的遍历不变概率，$\phi$ 为可测截面，$\pi F=f\pi$、$F\phi=\phi f$、$\pi\phi=\mathrm{id}$ 均处处成立。若 $a$ 是正的基底指数，几乎处处严格大于所有垂直指数，则对几乎每个 $x$，投影

$$
\pi\colon W_F^{\ge a}(\phi x)\longrightarrow W_f^{\ge a}(x)
$$

为双射。两条叶的维数相同且几乎处处为常数。投影在指定中心的叶坐标下是局部 $C^{1+\beta}$ 微分同胚，两个方向的导数在局部都有 Hölder 估计。全叶双射是集合层面的结论。定理给出一个共同谱隙和实现快集的参数化，无需提供谱重数表或可测坐标族。

**连续截面的饱和性判据**　[Saturation.lean](PesinBridge/Saturation.lean) 中的 `graph_germ_criterion` 增加 $\phi$ 连续的假设。对几乎每个 $x$，记提升叶参数化为 $P$，基底叶参数化为 $L$。则

$$
\left(\exists U\ni 0\text{ 开},\ P(U)\subseteq\phi(M)\right)
\quad\Longleftrightarrow\quad
\phi\bigl(L(\mathbb R^{d_u})\bigr)=P(\mathbb R^{d_u}).
$$

等式成立时，截面在中心附近的叶坐标中与投影的局部逆一致。判据本身没有熵假设。整叶投影双射只给出每个基底点在提升叶中有唯一原像，截面是否恰好取这个原像是另一个问题。

## Theorem A 的熵与饱和性

入口是 [TheoremAEntropy.lean](PesinBridge/TheoremAEntropy.lean) 中的 `InvariantGraphs.theoremA_entropy`。在以上光滑性与谱隙假设下取连续不变截面，先得到共同阈值 $0<\tau<a$ 和几乎处处定义的快叶。给定满足下述条件的底分割 $\xi$，定理构造图测度 $\nu=\phi_*\mu$ 的递增从属生成分割 $\zeta$。两边的部分熵均有限。记 $\Delta=h_\mu(f,W_f)-h_\nu(F,W_F)$，则 $\Delta\ge 0$，并且

$$
\begin{aligned}
\Delta=0
&\iff \pi_*\nu^{\zeta}_{\phi x}=\mu^\xi_x \quad (\mu\text{-a.e. }x)\\
&\iff \phi(W_f(x))=W_F(\phi x) \quad (\mu\text{-a.e. }x),\\
\Delta>0
&\iff \phi(W_f(x))\ne W_F(\phi x) \quad (\mu\text{-a.e. }x).
\end{aligned}
$$

这里的条件测度等式对应构造出的这一对分割。饱和情形的局部正则性由 `FastPairAt` 的最后一项给出，作用在典型中心附近。

### 还需提供的底空间数据

[LossDichotomy.lean](PesinBridge/LossDichotomy.lean) 中的 `BasePartition` 要求标准 Borel 标签可测且递增，几乎处处原子包含于快叶且包含以中心为基点的一个正半径反向管。还要求所有有限编码的一步 Shannon 条件熵有共同上界，以及底空间条件测度满足 `TubeSupport`。后者等价于局部叶坐标下的满支撑。它要求一小片底盘的每个非空相对开集都有正质量，仅知道中心在支撑里还不够。定理没有假设提升叶上的绝对连续性。

### 证明中的独立结果

1. [FastGeneration.lean](PesinBridge/FastGeneration.lean) 对完整未来名字作条件抽样。一对同名点反向渐近，而条件对测度具有回归性，因此两点几乎处处相同。
2. [LiftLabel.lean](PesinBridge/LiftLabel.lean) 用基底标签和叶上提升后的条件概率构造分割。[GraphSubordinate.lean](PesinBridge/GraphSubordinate.lean) 在图测度的同一个 Borel 满测集上验证从属性。[GraphEntropy.lean](PesinBridge/GraphEntropy.lean) 把条件概率和熵传回总空间。
3. [FiniteRate.lean](PesinBridge/FiniteRate.lean) 将有限编码的 Shannon 上确界与一步条件原子质量的负对数积分联系起来。[EntropyRigidity.lean](PesinBridge/EntropyRigidity.lean) 用质量比的积分界和对数的严格不等式刻画等号，再由一步质量沿轨道的乘积推出全部条件分布相等。
4. [SupportGerm.lean](PesinBridge/SupportGerm.lean) 用底盘支撑、截面连续性和叶上投影单射得到局部图像包含。[SaturationLaws.lean](PesinBridge/SaturationLaws.lean) 得到整叶结论。
5. [PartialEntropy.lean](PesinBridge/PartialEntropy.lean) 证明任何两个递增从属标签都给出相同的部分熵。交叉条件质量几乎处处为正，两种计算共同细分质量的方式给出一个余边界。证明无需假设转移函数可积。[EntropyGap.lean](PesinBridge/EntropyGap.lean) 还证明同一开谱隙中两个已实现的熵值一致。

## 如何从 Castro 的全不稳定叶得到快叶

1. [Shift.lean](PesinBridge/Shift.lean) 把线性余循环 $A$ 换成 $e^{-\sigma}A$。Lean 证明每个非零向量的指数恰好减少 $\sigma$，正反向对数可积性仍成立。在这个余循环上调用 Castro 的适配标架定理。还原比例以后，原导数的两个块分别满足下界 $e^{a-\varepsilon}$ 和上界 $e^{\sigma+\varepsilon}$。[Spectrum.lean](PesinBridge/Spectrum.lean) 处理重数与共同谱隙。
2. [Affine.lean](PesinBridge/Affine.lean)、[Inverse.lean](PesinBridge/Inverse.lean) 与 [Atlas.lean](PesinBridge/Atlas.lean) 在原流形上重写真实的非线性映射，证明原点导数、线性逆的一致界、径向距离比较与导数的 Hölder 界。用平移后的线性标架选坐标，始终迭代原微分同胚。
3. [Nonlinear.lean](PesinBridge/Nonlinear.lean) 在沿轨道缓慢变化的半径上截断，调用 Castro 的非自治图变换。[Rates.lean](PesinBridge/Rates.lean) 证明阈值两侧可用的速率给出同一张图。[Discs.lean](PesinBridge/Discs.lean) 还给出了坐标内图像在中心的切向性。
4. [Orbit.lean](PesinBridge/Orbit.lean) 从径向下界得到反向坐标。[Leaves.lean](PesinBridge/Leaves.lean) 证明任一满足严格收缩条件的点最终进入每个足够晚的局部快盘，也证明组装所得的叶上每个点都满足严格收缩条件。[Immersion.lean](PesinBridge/Immersion.lean) 保留原 Hölder 指数。
5. [Paper.lean](PesinBridge/Paper.lean) 证明论文的 `InvariantGraphs.FastLeaf` 与 `SmoothDynamics.FastLeaves.leaf` 相等。[Global.lean](PesinBridge/Global.lean) 由内蕴谱条件构造所需数据。[Paired.lean](PesinBridge/Paired.lean) 将结论沿可测半共轭拉回基底，用于图测度。

例如在 $0<b<a$ 且没有其它中间指数时，取 $b<\sigma<\tau<a$。普通不稳定叶包含两个正指数方向，快叶的速率检验会排除 $b$ 方向。只对线性部分作平移是为了让两种正指数能在同一套坐标中分开处理。

6. [Center.lean](PesinBridge/Center.lean)、[LinearFast.lean](PesinBridge/LinearFast.lean)、[Intrinsic.lean](PesinBridge/Intrinsic.lean) 和 [Band.lean](PesinBridge/Band.lean) 依次把切向性放回流形、刻画水平块的反向收缩、移回内蕴导数，并用反向增长过滤识别 Oseledets 快空间。[Projection.lean](PesinBridge/Projection.lean) 在同一局部分支上应用逆函数定理。[Submersion.lean](PesinBridge/Submersion.lean) 从光滑投影的假设生成谱数据。
7. [Tube.lean](PesinBridge/Tube.lean) 用所有反向时刻的距离上界 $R e^{-\tau n}$ 定义闭集。由 [TubeLocal.lean](PesinBridge/TubeLocal.lean)，较小的这种集合落在选定的局部叶片上，投影在那里单射，像覆盖基底中更小的同类集合。[TubeMeasurable.lean](PesinBridge/TubeMeasurable.lean) 通过紧性证明固定半径的好中心集是 $G_\delta$ 集。只需对有理半径应用 Poincaré 回归。
8. [TubeGlobal.lean](PesinBridge/TubeGlobal.lean) 允许每个待提升的点选取自己的反向回归时刻。投影满射的证明先得到一个非严格速率界，随后在同一谱隙内降低阈值，恢复定义所需的严格不等式。单射的证明同时拉回任意两个原像。两个证明都只要求中心回归。
9. [Germ.lean](PesinBridge/Germ.lean) 把“闭集包含一小片快叶”改写成可测条件。[Backwards.lean](PesinBridge/Backwards.lean) 证明，对闭的正向不变集，只要正测度的中心有这种局部包含，几乎处处就有整叶包含。

## 证明范围

- 快叶构造处理阈值上方有指数的情形。一般的零维快空间分支、可测参数化族和从属生成分割的完整构造仍待处理。
- 这里的投影主定理针对不变图测度及 $a$ 大于所有垂直指数的情形。未对任意因子测度、任意阈值证明相同结论。中心处的局部微分同胚性质尚未传递到叶上每个点。
- 尚需从光滑体积等原始假设构造满足上述全部条件的底分割，特别是证明局部满支撑和熵上界。一般光滑情形的 Ledrappier–Young 公式以及正损失时的维数估计仍未完成。

## 验证结果

Lean 4.36.0。70 个扩展模块与 3 个论文模块，共 790 项声明通过公理检查。允许的公理只有 `propext`、`Classical.choice`、`Quot.sound`。逐模块 `leanchecker` 重放全部通过。日志见 [构建](verification/build.txt)、[公理](verification/axioms.txt) 和 [重放](verification/replay.txt)。[依赖差异](verification/imports.txt) 每行记录调整的相对模块路径、原始 SHA-256 和调整后的 SHA-256。

## 复现

使用 Lean 4.36.0、Git、elan 和 Python 3，在仓库的 `extensions/pesin` 目录运行以下命令。首次下载依赖和 Mathlib 缓存需要网络和足够磁盘空间。保留现成的锁文件。Windows 如使用 Python 启动器，可把命令中的 `python` 换为 `py -3`。

```sh
lake exe cache get
python tools/compact.py
lake --packages=.lake/compact.json build
lake --packages=.lake/compact.json env lean -DwarningAsError=true test/Axioms.lean
lake --packages=.lake/compact.json env python tools/replay.py
```

内存有限时可把环境变量 `LEAN_NUM_THREADS` 设为 2。Linux 本次编译使用 3。逐模块重放默认串行，可通过 `REPLAY_JOBS` 调整。新模块开启警告即错误。公理检查覆盖所有新增模块和三份论文模块中的声明，包括生成和私有声明。重放以各模块导入后的环境为起点，不单独重放整个 Mathlib。

扩展按相对路径引用仓库根目录。验证时用 Lake 的本地路径覆盖指向固定版本的外部依赖，使用标准 Mathlib 缓存。[compact.py](tools/compact.py) 在 `.lake/compact-pesin` 中创建独立副本，将 Castro 库七处 `import Mathlib` 换为所需子模块，在一处补入 Hausdorff 测度的导入。只调整导入，不改定义、定理、证明或选项。脚本生成的两个源码目录已与实测依赖逐文件比对。原始整包导入配置未完成全量测试。

## 依赖和来源

- M. M. Castro 的 [Lean 工程](https://github.com/Manzatto/exponencial_mixing_implies_wip_for_SRB_measures/tree/c1d64fefda04df5a24ee4cdb93ed32deb82dcb69) 提供 Lyapunov 范数、适配标架、局部坐标、图变换与叶组装等基础定理。这里按固定版本引入依赖。压缩包不包含该仓库的源码。
- [本仓库根目录](../../README.zh.md) 提供快集、切空间分解和谱传递。其可选的 `SmoothDynamicsErgodic.BundleSpectrum` 复用 Castro 依赖自带的 `ErgodicTheory` 子集，避免重复注册同名模块。将来与整篇论文合并时，应统一 `ErgodicTheory` 来源，原论文的熵模块还需要更完整的依赖。
- 论文原工程 `TheoremA-Geometry-Lean4` 的 `InvariantGraphs/Leaves.lean`、`InvariantGraphs/Spectrum.lean`、`InvariantGraphs/Projection.lean` 按原文件纳入，已逐字节比对。本包独立于原论文工程。
- [验证记录](verification/) 给出构建、公理检查、逐模块重放及依赖导入调整的摘要。
