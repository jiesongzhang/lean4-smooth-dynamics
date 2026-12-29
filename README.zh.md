# 光滑动力系统的 Lean 4 引理库

[English](README.md) · [可运行的例子](test/Examples.lean) · [公理检查](test/Axioms.lean)

主库直接依赖 mathlib，版本固定为 Lean 和 mathlib 4.36.0。每个模块可以单独导入。

## 按主题导入

`import SmoothDynamics` 导入整个核心库，也可以只导入下表中的一个主题。原来的单模块路径均可继续使用。

| 导入路径 | 内容 |
| --- | --- |
| [`SmoothDynamics.Geometry`](SmoothDynamics/Geometry.lean) | 标架、体积增长、浸没、剪切与雅可比畸变 |
| [`SmoothDynamics.Hyperbolicity`](SmoothDynamics/Hyperbolicity.lean) | 导数余循环、增长率、Pesin 块、快集与稳定图 |
| [`SmoothDynamics.Conditioning`](SmoothDynamics/Conditioning.lean) | 条件测度、推前、柱集质量与过去分割 |
| [`SmoothDynamics.Dimension`](SmoothDynamics/Dimension.lean) | 双速观测、熵、局部维数与横向估计 |
| [`SmoothDynamics.GraphEstimates`](SmoothDynamics/GraphEstimates.lean) | 图测度、振荡、装填与加权覆盖估计 |

[遍历论扩展](SmoothDynamicsErgodic/README.md) 在 `test/` 下单独构建。
不变图定理、Ledrappier–Young 公式等项目的入口和复现版本见[项目索引](extensions/README.md)。
[核心库版本记录](https://jiesongzhang.github.io/jzl/2612.0001/)

## 构建与检查

在已安装 Git 和 elan 的电脑上，进入项目根目录后运行以下命令。

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true test/Examples.lean
lake env lean -DwarningAsError=true test/Axioms.lean
```

另可在 Bash 或 Git Bash 运行 `bash test/replay.sh`，逐个模块用 Lean 内核复核。

使用 `import SmoothDynamics` 可以导入主库的全部结果。只做条件测度时可以单独写
`import SmoothDynamics.ConditionalPlaques`。可选的遍历论模块有独立构建命令。

## 切空间分解与体积

以下结果适用于带连续黎曼度量、以欧氏空间为模型的紧致无边界流形。前三个模块只用 mathlib。

| 模块 | 在 `SmoothDynamics` 下的入口 | 结论 |
|---|---|---|
| [Frame](SmoothDynamics/Frame.lean) | `Frame.choose`、`Frame.mat_spec` | 构造可测标架，标架及其逆的范数有统一上界。$C^1$ 映射的导数在这些标架下有界可测。 |
| [Submersion](SmoothDynamics/Submersion.lean) | `Frame.surjective_mfderiv_at` | 浸没在该点的微分满射，此处无需紧致性。 |
| [RiemannianVolume](SmoothDynamics/RiemannianVolume.lean) | `RiemannianVolume.euclidean_ball_bound` | 坐标下有光滑正密度的测度满足 $m(B(x,r))\le C r^d$，同一常数适用于所有球心及半径 $r>0$。 |

可选模块 [BundleSpectrum](SmoothDynamicsErgodic/BundleSpectrum.lean) 调用
`lean4-ergodic-theory` 的双边矩阵版乘法遍历定理。对带遍历不变概率的 $C^1$ 微分同胚 $F$，
`SmoothDynamics.Frame.oseledets_splitting` 在切空间中给出 Oseledets 分解。
各指数空间在所选标架下可测，随 $DF$ 等变，维数几乎处处恒定。

若 $\pi F=f\pi$，其中 $F,f$ 是 $C^1$ 微分同胚，$\pi$ 是纤维维数为正的 $C^1$ 浸没，
则 `SmoothDynamics.Frame.spectrum` 在同一满测度集上对所有实数 $\lambda$ 证明

$$
D\pi_z E^F_\lambda(z)=E^f_\lambda(\pi z),\qquad
m_F(\lambda)=m_f(\lambda)+
\dim(E^F_\lambda(z)\cap\ker D\pi_z).
$$

底空间和垂直方向可以有相同的指数。对每个高于垂直最大指数的阈值，微分在相应快子空间之间给出同构。
该定理允许从可逆遍历保概率系统经可测半共轭观测 $F$。参见[恒等观测的例子](test/ErgodicExamples.lean)
和下文可选模块的验证命令。

## 从属分割与条件维数

| 方向 | 模块 | 结论和条件 |
|---|---|---|
| 从属分割 | [BoundaryClearance](SmoothDynamics/BoundaryClearance.lean)、[Subordinate](SmoothDynamics/Subordinate.lean) | 对紧空间上的有限不变测度，用 Tonelli 和 Borel–Cantelli 选出边界可控的有限分割。若始终反向接近的点对满足统一指数收缩，则过去名字给出递增、生成、局部从属的分割。 |
| 迭代导数 | [DerivativeCocycle](SmoothDynamics/DerivativeCocycle.lean) | 在赋范空间上证明半共轭下的导数关系、垂直核不变性，以及已知双向增长分解时的投影公式。 |
| 条件测度 | [ConditionalTower](SmoothDynamics/ConditionalTower.lean)、[ConditionalTransport](SmoothDynamics/ConditionalTransport.lean) | 条件核满足塔式性质，且经保测因子推前后等于目标条件核。等式对所有可测测试集同时成立。 |
| 柱集信息 | [ConditionalCylinder](SmoothDynamics/ConditionalCylinder.lean)、[InfoLimit](SmoothDynamics/InfoLimit.lean) | 递增分割的条件柱集质量满足乘法公式。平均信息有有限上确界时，递减概率的极限几乎处处为正且对数可积。 |
| 局部维数 | [LocalDimension](SmoothDynamics/LocalDimension.lean) | 开闭球等价，限制到相对邻域、正数归一化、双 Lipschitz 换坐标都保持局部维数。 |
| 稳定图 | [StableGraph](SmoothDynamics/StableGraph.lean) | 在完备乘积空间上，由两个收缩估计和逐纤维满射推出唯一不动点、全局 Lipschitz 稳定图和指数跟踪。包含小 Lipschitz 扰动的判据。 |
| Pesin 块 | [PesinBlocks](SmoothDynamics/PesinBlocks.lean) | 双向次线性增长推出慢变半径。给定可测的半径和代价，在遍历情形下可选统一块，几乎处处正负向无穷次访问。 |
| 熵与维数 | [EntropyDimension](SmoothDynamics/EntropyDimension.lean) | 若一族集合质量的指数为 $-h$，内外球半径指数均为 $-\chi<0$，则全尺度局部维数为 $h/\chi$。相邻层双边质量估计可推出维数增量公式。 |

## 两个扩张速率

令有限观测为 $p$，慢观测为 $b\circ p$。完整原子固定 $p$ 的过去，快原子还固定慢观测的全部未来。记给定快原子和完整原子时下一符号的条件熵分别为 $h_1,h_2$。
在可逆遍历保概率系统上，[rectangle_rate](SmoothDynamicsErgodic/RectangleRate.lean) 证明，给定过去后，观察 $k(n)$ 步完整符号及 $n$ 步慢符号所得矩形的负对数概率除以 $n$，几乎处处趋于 $h_2-(1-\theta)h_1$，其中 $k(n)/n\to\theta$。两类符号允许相关。

取 $\theta=\chi_2/\chi_1$。若快柱集及矩形分别满足相应速率的相对内外球包含，
[two_rate](SmoothDynamicsErgodic/LedrappierYoung.lean) 给出

$$
\delta_1=h_1/\chi_1,\qquad
\delta_2=\delta_1+(h_2-h_1)/\chi_2.
$$

[exact_on_plaques](SmoothDynamicsErgodic/ExactDimension.lean) 进一步识别几乎每个原子上条件测度的上下 Hausdorff 维数，包含零维情形。应用于一般光滑系统时，仍需验证编码、速率和叶片的几何估计。

主库的 [RectangleMass](SmoothDynamics/RectangleMass.lean) 给出有限时间等式。
[TransverseDimension](SmoothDynamics/TransverseDimension.lean) 另证一个横向维数下界。具有 Besicovitch 覆盖性质时，若细原子下维数至少为 $d$，沿细原子常值的局部 $\alpha$-Hölder 横向坐标给出的投影下维数至少为 $c$，则粗原子下维数至少为 $d+\alpha c$。这一步参考了冯德军的平面证明和[对应 Lean 实现](https://github.com/sascha2718/lean-fractal-geometry/blob/2f3f2589cf364811ba240b2195a583cd2228f870/FractalGeometry/SelfAffine/FengLedrappierYoung.lean)。上面的双速率等式由矩形质量直接证明。

## 可选的遍历论模块

[SmoothDynamicsErgodic.lean](SmoothDynamicsErgodic.lean) 复用
[lean4-ergodic-theory](https://github.com/marcmorningstar/lean4-ergodic-theory)
的双边矩阵版乘法遍历定理、有限分割信息公式及 Birkhoff 定理。设 $p_n(x)$ 为在当前标签条件下，
经过 $n$ 步观察到实际标签的条件概率。`cylinder_rate` 证明
$\log p_n(x)/n\to-h$ 几乎处处成立。需要遍历概率、递增的标准 Borel 标签分割，
以及下一时刻标签的规范有限近似之条件熵有有限上确界 $h$。无需可逆性或生成性。

在仓库根目录执行以下命令即可单独验证。主库仍可只装 mathlib。

```sh
cd test
lake exe cache get
lake build
lake env lean -DwarningAsError=true ErgodicExamples.lean
lake env lean -DwarningAsError=true ErgodicAxioms.lean
bash replay-ergodic.sh
```

## 不变图问题中的其他步骤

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

## 振荡与维数估计

| 模块 | 主要结论 |
|---|---|
| [ConeRates](SmoothDynamics/ConeRates.lean) | 从带扰动的分块估计构造局部管状邻域。在连通参数族上，若一致指数衰减失败，则每个充分大的时刻都有分离点。也证明了谱隙内的速率提升。 |
| [HolderRemainder](SmoothDynamics/HolderRemainder.lean) | 对线段上的非线性余项作估计，允许参考导数取在线段以外，并计入移动坐标的放大。 |
| [GraphPacking](SmoothDynamics/GraphPacking.lean) | 沿连通集的振荡推出图的下盒维数界。对全有界集，覆盖数的幂次定义与对数下极限定义等价。 |
| [ErgodicGraph](SmoothDynamics/ErgodicGraph.lean) | 遍历系统有 Lipschitz 因子时，先限制在任意正测可测集上再推前，下 Hausdorff 维数保持不变。 |
| [PartialGrowth](SmoothDynamics/PartialGrowth.lean) | 非负数列有正的指数增长率时，部分和保持同一增长率。 |
| [WeightedPlaque](SmoothDynamics/WeightedPlaque.lean) | 用有限覆盖中的质量损失与加权积分估计推出幂次尾界。 |
| [TorusShear](SmoothDynamics/TorusShear.lean) | 由另一坐标决定的可测平移保持乘积测度。特别地，任意有限维单位环面上的坐标剪切保持 Haar 体积。 |
| [IntervalVelocity](SmoothDynamics/IntervalVelocity.lean) | 由逐点的实速度界推出闭区间上的一致差分估计。 |
| [JacobianDistortion](SmoothDynamics/JacobianDistortion.lean) | 由收缩轨道上的 Hölder 估计证明雅可比几何平均的统一比较，再用一个畸变因子控制极端奇异值。 |
| [ReturnWindow](SmoothDynamicsErgodic/ReturnWindow.lean)（可选） | 对任意 $0<u<v$，几乎每条轨道在所有充分大的 $(ut,vt)$ 中均访问给定正测集，再将回访时刻的估计推广至所有充分小的半径。 |
| [LowerDimension](SmoothDynamicsErgodic/LowerDimension.lean)（可选） | 对每个严格小于下 Hausdorff 维数的固定指数，在几乎每个中心得到小球质量上界。 |

## 可选的 Pesin 理论

[快叶扩展](extensions/pesin/README.zh.md) 在正谱隙中构造单射浸入快叶，允许慢方向仍有正指数。对紧连通光滑黎曼流形上绝对连续的遍历不变概率，[fast_entropy_of_spectrum](extensions/pesin/PesinBridge/FastEntropyFormula.lean) 在指定阈值给出条件密度和快叶部分熵积分公式。这一定理可独立于图系统使用。

设光滑因子映射的微分处处满射，纤维维数为正，且有连续不变截面。假设某个正基底指数大于图测度下的所有垂直指数。在上述基底假设下，[theoremA_formula](extensions/pesin/PesinBridge/TheoremAFormula.lean) 构造两个从属分割并证明部分熵损失非负。[theoremA_zero](extensions/pesin/PesinBridge/TheoremAZero.lean) 证明零损失等价于几乎处处整条快叶饱和。此时在整条叶的参数下，截面与投影互为微分同胚，两个方向的导数均局部 Hölder 连续。正损失等价于几乎处处不饱和。

[theoremA](extensions/pesin/PesinBridge/TheoremA.lean) 将上述结论与正损失分支合并。记基底维数为 $k$，图测度为 $\nu$。若 $\Delta>0$，则最大垂直指数满足 $0<b<a$，并有 $\underline{\dim}_H\nu\ge k+(1/b-1/a)\Delta>k$ 和 $\underline{\dim}_B\Phi(M)\ge k+1-b/a$。[中文证明说明](extensions/pesin/TheoremA.zh.md) 介绍如何只用所选快叶和垂直方向推出这两条下界。

[theoremC](extensions/pesin/PesinBridge/TheoremC.lean) 在正损失下选出零或一个正垂直指数 $\gamma$，将内蕴振荡的对数比限制在 $[\gamma/A,\gamma/a]$ 之间，并将下盒维估计改进为 $k+1-\gamma/a$。[two_graphs](extensions/pesin/PesinBridge/ExampleGraphs.lean) 在同一个猫映射上构造垂直谱相同、每个中心的振荡指数都不同的两个射影斜积。[中文说明](extensions/pesin/TheoremC.zh.md) 给出证明和适用范围。[一般 Fourier 例子](extensions/ly-graphs/Examples.zh.md) 给出非正交频率下的光滑射影斜积、逐点最优指数、完整快叶和精确盒维数。[猫映射的快熵](extensions/ly-graphs/CatEntropy.zh.md) 进一步给出图测度的精确维数。

[非自治坐标模型](extensions/pesin/PesinBridge/AbsoluteHolonomy.lean) 还给出了平行横截面之间快叶 holonomy 的双向绝对连续性。扩展使用独立的 Lake 工程，主库的默认依赖保持不变。

## 中心图与因子比较

[提升映射只需 $C^1$ 的维数判据](extensions/pesin/PesinBridge/DRegularity.lean) 从维数没有增加推出典型快叶上的点态 Lipschitz 估计。[中心图的证明说明](extensions/pesin/TheoremD.zh.md) 列出中间定理需要的几何条件。

[联合工程](extensions/ly-graphs/README.md) 接入独立的 Ledrappier–Young 库。[Theorem B](extensions/ly-graphs/TheoremBGeneral.lean) 从光滑因子映射和遍历测度构造双向旗标并给出维数比较。[逐点版本](extensions/ly-graphs/TheoremBPointwise.lean) 还允许中性方向。

[Theorem D](extensions/ly-graphs/CenterGraphs.zh.md) 从二维环面的双曲整自同构出发，构造它与圆周恒等映射的乘积的统一 $C^1$ 邻域。对有绝对连续遍历概率且中心指数非零的 $C^2$ 扰动，得到严格 Hausdorff 维数增益、下盒维数估计和强弧上的夹角振荡指数。若二阶导数 Hölder 连续，还得到图测度的精确维数公式。[局部版本](extensions/ly-graphs/TheoremDLocal.lean) 给出正测度开集上的下盒维数下界和环境球中违反 Hölder 界的点所占的比例。

## 证明边界

证明由 OpenAI Codex 辅助编写。公理检查只允许 `propext`、`Classical.choice` 和 `Quot.sound`。快叶扩展处理快空间维数为正的情形。Theorem A 有独立的直接证明。双向旗标与精确维数的依赖和适用条件见[联合工程](extensions/ly-graphs/README.md)。欢迎提交可复用的引理和对定理表述的审查。

## 开源许可

本库采用 [Apache-2.0](LICENSE) 许可。
