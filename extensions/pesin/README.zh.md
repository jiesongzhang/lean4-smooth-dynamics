# 非一致非分形不变原理的 Theorem A、C 与 Pesin 快叶

这是针对 [A nonuniform non-fractal invariance principle](https://jiesongzhang.github.io/jzm/2612.0001/) 的独立 Lean 4 工程。论文原工程中定义快集的三个模块保持原样。入口为 `import PesinBridge`。

## Theorem C 和 §6 的例子

[theoremC](PesinBridge/TheoremC.lean) 在正损失下选出零或一个正垂直指数 $\gamma$，将内蕴振荡的对数比限制在 $[\gamma/A,\gamma/a]$ 之间，并将下盒维估计改进为 $k+1-\gamma/a$。[two_graphs](PesinBridge/ExampleGraphs.lean) 在同一个猫映射上构造垂直谱相同、每个中心的振荡指数都不同的两个射影斜积。[中文说明](TheoremC.zh.md) 给出证明和适用范围。

## 提升映射为 $C^1$ 时的维数判据

[no_gain_leaf_Lipschitz_C1](PesinBridge/DRegularity.lean) 只需基底的光滑快叶理论。当垂直增长率低于快叶阈值时，图测度下 Hausdorff 维数没有增加会迫使截面沿典型快叶点态 Lipschitz。[中心图应用](PesinBridge/DCenter.lean) 在典型小盘、射影坐标和强叶斜率比较等假设下，得到 Theorem D 的三个端点结论。[联合工程](../ly-graphs/CenterGraphs.zh.md) 在具体环面乘积的小扰动上验证几何条件，同时给出两种时间方向的结论。[证明与几何条件](TheoremD.zh.md)

## Theorem A

主入口为 [TheoremA.lean](PesinBridge/TheoremA.lean) 中的 `InvariantGraphs.theoremA`。设基底和总空间为紧连通无边界光滑黎曼流形，光滑投影是纤维维数为正的下沉映射，两个微分同胚分别为 $C^{1+\alpha}$ 和 $C^{1+\beta}$，$\Phi$ 为连续等变截面。记 $k=\dim M$，设基底的遍历不变概率 $\mu\ll\mathcal H^k$，$\nu=\Phi_*\mu$。正基底指数 $a$ 几乎处处大于图上的每个垂直指数。

定理确定最大垂直指数 $b$，并在 $a$ 下方的共同谱隙中选取两边的部分熵。损失 $\Delta=h_{\rm base}-h_{\rm graph}$ 非负。零损失等价于几乎处处整条快叶饱和，截面与投影在叶上互为 $C^{1+\min(\alpha,\beta)}_{\rm loc}$ 微分同胚。正损失时几乎处处不饱和，且 $0<b<a$，并有

$$
\dim_H\Phi(M)\ge\underline{\dim}_H\nu\ge
k+(1/b-1/a)\Delta>k,\qquad
\underline{\dim}_B\Phi(M)\ge k+1-b/a.
$$

[中文证明说明](TheoremA.zh.md) 介绍从长迭代的垂直导数到图上小球质量和振幅的推导。[WindowGain](PesinBridge/WindowGain.lean) 合并两种维数估计。独立的 [WeakFlag](PesinBridge/WeakFlag.lean) 与 [GraphBall](PesinBridge/GraphBall.lean) 分别处理有限旗标求和与条件球质量比较，主证明可以绕开这两步。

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

为双射。两条叶的维数相同且几乎处处为常数。投影在指定中心的叶坐标下是局部 $C^{1+\beta}$ 微分同胚，两个方向的导数在局部都有 Hölder 估计。这一版的整叶结论是集合层面的双射。定理给出一个共同谱隙和实现快集的参数化，无需提供谱重数表或可测坐标族。

**连续截面的饱和性判据**　[Saturation.lean](PesinBridge/Saturation.lean) 中的 `graph_germ_criterion` 增加 $\phi$ 连续的假设。对几乎每个 $x$，记提升叶参数化为 $P$，基底叶参数化为 $L$。则

$$
\left(\exists U\ni 0\text{ 开},\ P(U)\subseteq\phi(M)\right)
\quad\Longleftrightarrow\quad
\phi\bigl(L(\mathbb R^{d_u})\bigr)=P(\mathbb R^{d_u}).
$$

等式成立时，截面在中心附近的叶坐标中与投影的局部逆一致。判据本身没有熵假设。整叶投影双射只给出每个基底点在提升叶中有唯一原像，截面是否恰好取这个原像是另一个问题。

### 从中心到整条快叶的微分同胚

[RecurrentProjection.lean](PesinBridge/RecurrentProjection.lean) 在共同谱隙、中心局部可逆和整叶双射等条件下，把投影的正则性推广到典型快叶上的每个点。这一步只用截面的可测性和等变性，无需体积假设。

1. [CenterLower.lean](PesinBridge/CenterLower.lean) 在中心的小反向管内证明投影的双点距离下界。[TubeLower.lean](PesinBridge/TubeLower.lean) 证明这一条件可测，用中心的反向回归把下界传到叶上任意点。常数可以依赖点和半径。
2. [LeafLift.lean](PesinBridge/LeafLift.lean) 用反向管给出的叶拓扑，证明投影在整叶参数下连续。对浸入映射复合适当的线性投影后取局部逆，得到导数的 Hölder 估计。
3. [LeafDiffeomorphism.lean](PesinBridge/LeafDiffeomorphism.lean) 将距离下界传给导数。两条快叶的维数相同，故导数处处可逆。局部求逆保留 Hölder 指数。

## Theorem A 的熵与饱和性

[TheoremAFormula.lean](PesinBridge/TheoremAFormula.lean) 中的 `InvariantGraphs.theoremA_formula` 沿用整叶投影定理的全部假设，并要求截面 $\phi$ 连续，遍历不变概率 $\mu\ll\mathcal H^k$，其中 $k=\dim M$。证明从这些假设导出横向体积估计和切向 Jacobian。绝对连续性只要求在基底上成立。

定理选取共同阈值 $0<\tau<a$，使其几乎处处大于所有垂直指数。记 $\nu=\phi_*\mu$，$\xi,\zeta$ 为构造出的基底和图测度的递增从属生成分割。两边的部分熵都有限，损失 $\Delta=h_\mu(f,W_f)-h_\nu(F,W_F)$ 非负，并且

$$
\begin{aligned}
\Delta=0
&\iff \pi_*\nu^{\zeta}_{\phi x}=\mu^\xi_x \quad (\mu\text{-a.e. }x)\\
&\iff \phi(W_f(x))=W_F(\phi x) \quad (\mu\text{-a.e. }x),\\
\Delta>0
&\iff \phi(W_f(x))\ne W_F(\phi x) \quad (\mu\text{-a.e. }x).
\end{aligned}
$$

这里的条件测度等式对应构造出的这一对分割。[TheoremAZero.lean](PesinBridge/TheoremAZero.lean) 进一步证明，若 $\Delta=0$，则在几乎每对完整快叶的全局参数下，截面与投影互为逆映射。若基底与总空间的微分同胚的导数分别具有 Hölder 指数 $\alpha,\beta$，两个叶映射在**每一个参数点**都具有 $C^{1+\min(\alpha,\beta)}_{\mathrm{loc}}$ 正则性。

[FastEntropyFormula.lean](PesinBridge/FastEntropyFormula.lean) 中的 `InvariantGraphs.fast_entropy_of_spectrum` 只涉及基底，可以**预先指定阈值** $0<t<a$。若 $a$ 几乎处处是 $[t,\infty)$ 内最小的 Lyapunov 指数，且遍历不变概率 $\mu\ll\mathcal H^k$，则存在正的快叶维数 $d_u$，部分熵满足 $h_\mu(f,W_f)=\int\psi\,d\mu$。这里 $\psi$ 是下文构造的内蕴对数 Jacobian。几乎每个原子上的条件测度与 $\mathcal H^{d_u}$ 在该原子上的限制相互绝对连续，且有显式密度。

[TheoremAPartitions.lean](PesinBridge/TheoremAPartitions.lean) 在无需体积和熵假设的情形下构造两种分割。[TheoremADensity.lean](PesinBridge/TheoremADensity.lean) 构造叶体积核，证明几乎每个基底原子上的参考测度有限且有局部满支撑，并给出密度公式的充分条件。[TheoremAFubini.lean](PesinBridge/TheoremAFubini.lean) 由 $\mu\ll\mathcal H^k$ 推出基底条件测度对叶体积绝对连续。`theoremA_formula` 在同一对分割和同一参考核上给出全部熵与饱和性结论。

### 全局坐标模型中的快叶 holonomy

[AbsoluteHolonomy.lean](PesinBridge/AbsoluteHolonomy.lean) 中的 `SmoothDynamics.Pesin.absolute_continuity_gap_holonomy` 可以独立调用。考虑固定原点的非自治微分同胚序列，作用在 $E_u\times E_s$ 上。原点处导数分块对角，快块最小伸长率至少为 $e^a$，慢块范数至多为 $e^b$，导数及其逆在原点一致有界。正逆映射的非线性余项的 Lipschitz 常数和正向导数的 $\beta$-Hölder 常数均不超过 $\delta$，其中 $0<\beta\leq1$。完整定义见 [GapSequence.lean](PesinBridge/GapSequence.lean)。

当 $\max(0,b)<t<a$ 且 $\delta$ 足够小时，任意两张平行横截面 $\{u\}\times E_s$ 和 $\{v\}\times E_s$ 之间存在唯一的快叶 holonomy $H$。记 $P_n$ 为向过去迭代 $n$ 步，$H(x)=y$ 当且仅当 $\sup_{n\geq0}e^{tn}\|P_n(u,x)-P_n(v,y)\|$ 有限，此时上确界至多为 $\|u-v\|$。$H$ 是同胚。给定 $\|u-v\|$ 的上界，同一组参数下的所有序列共用一个常数 $J$，对任意 Haar 测度 $\kappa$ 和任意子集 $U$ 都有

$$
\kappa(H(U))\leq J\kappa(U),\qquad
\kappa(H^{-1}(U))\leq J\kappa(U).
$$

[SequenceZoom.lean](PesinBridge/SequenceZoom.lean) 取 $\max(0,b)<\sigma<t$，把时刻 $-n$ 的坐标乘以 $e^{\sigma n}$。两块的指数同时减去 $\sigma$，因而在 $b>0$ 时也能使用 Castro 的图变换和投影 Jacobian 估计。[GapPartner.lean](PesinBridge/GapPartner.lean) 在有限轨道段的最早时刻匹配慢坐标，再用锥估计与紧性得到全程配对。[GapHolonomy.lean](PesinBridge/GapHolonomy.lean) 和 [HolonomyLimit.lean](PesinBridge/HolonomyLimit.lean) 用有限时间比较证明唯一性和双向体积估计。

### 流形上的横向体积估计

[GapFubini.lean](PesinBridge/GapFubini.lean) 在同一谱隙中选取低于熵阈值的跟踪速率。[FrameFubini.lean](PesinBridge/FrameFubini.lean) 用有限轨道段证明 [FastFubini](PesinBridge/FastFubini.lean) 性质。若一个 Borel 集与每条快叶的交集都是 $d_u$ 维 Hausdorff 零集，则它是 $\mu$ 零集。

1. [ReturnScale.lean](PesinBridge/ReturnScale.lean) 和 [AlignedBox.lean](PesinBridge/AlignedBox.lean) 在同一坐标图中选取一族中心集有正测度的快叶片。[ReturnAnchors.lean](PesinBridge/ReturnAnchors.lean) 用标架相容的中心逼近回访点。[ReturnRealization.lean](PesinBridge/ReturnRealization.lean) 在每次回访的轨道段上构造坐标映射。只需在两端控制标架和半径，中间允许缓变。
2. [ReturnPacking.lean](PesinBridge/ReturnPacking.lean) 比较同一横截面上的点对。当两个源邻域相交时，[慢锥估计](PesinBridge/SlowCone.lean) 用同一欧氏坐标图中回访点的间距控制加权轨道距离。[TerminalComparison.lean](PesinBridge/TerminalComparison.lean) 与 [TerminalPacking.lean](PesinBridge/TerminalPacking.lean) 据此选出有限覆盖，其重数上界与回访时间无关。
3. [RecurrentSlices.lean](PesinBridge/RecurrentSlices.lean) 证明有正测度的一组水平参数，使回访点集的横向体积无穷多次超过同一正下界。[RecurrentComparison.lean](PesinBridge/RecurrentComparison.lean) 证明，若参考层上的标签集体积为零，就会与这一下界矛盾。遍历性把结论从局部推广到全空间。[FubiniAtoms.lean](PesinBridge/FubiniAtoms.lean) 再利用[叶上标签的可数性](PesinBridge/TubeCountable.lean) 推出条件测度的绝对连续性。

[TheoremAPacking.lean](PesinBridge/TheoremAPacking.lean) 和 [TheoremABox.lean](PesinBridge/TheoremABox.lean) 保留为中间判据。在[坐标密度为正](PesinBridge/SmoothVolumeClass.lean)的情形下，[LocalComparison.lean](PesinBridge/LocalComparison.lean) 还可以直接使用横截面零测集估计或[平均管估计](PesinBridge/AveragedTube.lean)。

### 内蕴 Jacobian 和畸变估计

记 $T_n(x)=\operatorname{Tube}(f,t,1/(n+1),x)$。[TubeRatio.lean](PesinBridge/TubeRatio.lean) 使用环境度量下的 Hausdorff 体积定义可测函数 `tubeLogJacobian`。在典型快叶上，

$$
\psi(x)=\log\lim_{n\to\infty}
\frac{\mathcal H^{d_u}(f(T_n(x)))}{\mathcal H^{d_u}(T_n(x))}.
$$

[TubeRatioLimit.lean](PesinBridge/TubeRatioLimit.lean) 借助叶的内蕴拓扑证明极限存在。[IntrinsicArea.lean](PesinBridge/IntrinsicArea.lean) 中的 `ae_tube_jacobian` 证明，对几乎每个中心都能选取一个快叶参数化，使 $e^\psi$ 在**每个参数点**都等于切向 Jacobian。`fastFubini_of_spectrum` 同时给出整条叶上体积的一步换元公式和快叶的 Fubini 性质。

[PointwiseHolder.lean](PesinBridge/PointwiseHolder.lean) 比较相邻两次迭代后的面积。[JacobianBlock.lean](PesinBridge/JacobianBlock.lean) 利用管体积有限性和各正向观测函数图像的局部正质量，选出一个正测度块。存在统一的 $r,\gamma,D>0$ 和 $C\ge0$，使块中每个 $z$、每个 $w\in\operatorname{Tube}(f,t,r,z)$ 和每个 $j\ge0$ 都满足

$$
|\psi(f^jz)-\psi(f^jw)|\le C e^{Dj}d(f^jz,f^jw)^\gamma.
$$

[ReturnDistortion.lean](PesinBridge/ReturnDistortion.lean) 和 [BlockJacobian.lean](PesinBridge/BlockJacobian.lean) 利用次线性等待时间，将反向估计中 Hölder 常数的增长率控制在 $\gamma t$ 以下，从而得到有界管内[畸变级数](PesinBridge/JacobianDistortion.lean)的可和性。[AtomBound.lean](PesinBridge/AtomBound.lean) 证明 $\psi$ 可积，得到 [VolumeJacobian](PesinBridge/VolumeJacobian.lean) 所需的全部结论。

### 条件密度与熵

[FastDensity.lean](PesinBridge/FastDensity.lean) 调用 Castro 的收缩原子密度定理。以 $K_x$ 简记 $K_{\xi(x)}$，则对几乎每个 $x$，

$$
W_x(y)=\exp\!\sum_{n\ge1}\big(\psi(f^{-n}x)-\psi(f^{-n}y)\big),\quad
Z_x=\int W_x\,dK_x,\quad
\mu_x^\xi=\frac{W_x}{Z_x}K_x.
$$

因此 $K_x\ll\mu_x^\xi$，局部满支撑传给条件测度。[JacobianEntropy.lean](PesinBridge/JacobianEntropy.lean) 证明

$$
-\log\mu_x^\xi(f^{-1}\xi(fx))
=\psi(x)+\log Z_x-\log Z_{fx},\qquad h_\mu(f,W_f)=\int\psi\,d\mu.
$$

这里无需假设 $\log Z$ 可积。[TheoremAEntropy.lean](PesinBridge/TheoremAEntropy.lean) 保留了另一种用法。若已有满足 [BasePartition](PesinBridge/LossDichotomy.lean) 的标签，可以直接从有限熵和局部满支撑推出损失判据。两条路线都没有假设图测度的条件绝对连续性。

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

- 快叶构造处理阈值上方有指数的情形。零维快空间分支和一般的可测参数化族仍待处理。构造分割和叶体积核时，无需选择可测参数化族。
- 这里的投影主定理针对不变图测度及 $a$ 大于所有垂直指数的情形。未对任意因子测度、任意阈值证明相同结论。
- 正损失分支使用单个快叶分割的直接证明。一般光滑情形的 Ledrappier–Young 公式、图测度精确维以及原文的 Theorem B、D不在本结论内。

## 验证结果

Lean 4.36.0。332 个扩展模块与 3 个论文模块，共 3103 项声明通过公理检查。允许的公理只有 `propext`、`Classical.choice`、`Quot.sound`。逐模块 `leanchecker` 重放全部通过。日志见 [构建](verification/build.txt)、[公理](verification/axioms.txt) 和 [重放](verification/replay.txt)。[依赖差异](verification/imports.txt) 每行记录调整的相对模块路径、原始 SHA-256 和调整后的 SHA-256。

## 复现

使用 Lean 4.36.0、Git、elan 和 Python 3，在仓库的 `extensions/pesin` 目录运行以下命令。首次下载依赖和 Mathlib 缓存需要网络和足够磁盘空间。保留现成的锁文件。Windows 如使用 Python 启动器，可把命令中的 `python` 换为 `py -3`。

```sh
lake exe cache get
python tools/compact.py
lake --packages=.lake/compact.json build
lake --packages=.lake/compact.json env lean -DwarningAsError=true test/Axioms.lean
lake --packages=.lake/compact.json env python tools/replay.py
```

内存有限时可把环境变量 `LEAN_NUM_THREADS` 设为 2。Linux 本次编译使用 5。逐模块重放默认串行，可通过 `REPLAY_JOBS` 调整。新模块开启警告即错误。公理检查覆盖所有新增模块和三份论文模块中的声明，包括生成和私有声明。重放以各模块导入后的环境为起点，不单独重放整个 Mathlib。

扩展按相对路径引用仓库根目录。验证时用 Lake 的本地路径覆盖指向固定版本的外部依赖，使用标准 Mathlib 缓存。[compact.py](tools/compact.py) 在 `.lake/compact-pesin` 中创建独立副本，将 Castro 库九处 `import Mathlib` 换为所需子模块，补入 Hausdorff 测度和 Portmanteau 定理的导入，为坐标和 holonomy 证明显式导入概率核定义、压缩映射、几何级数和线性算术预处理模块，并将 SRB 定义文件中的 Section2EM 导入缩减为所需的概率核模块。只调整导入，不改定义、定理、证明或选项。脚本生成的两个源码目录已与实测依赖逐文件比对。原始整包导入配置未完成全量测试。

## 依赖和来源

- M. M. Castro 的 [Lean 工程](https://github.com/Manzatto/exponencial_mixing_implies_wip_for_SRB_measures/tree/c1d64fefda04df5a24ee4cdb93ed32deb82dcb69) 提供 Lyapunov 范数、适配标架、局部坐标、图变换、叶组装、面积公式与密度识别等定理。这里按固定版本引入依赖。压缩包不包含该仓库的源码。
- [本仓库根目录](../../README.zh.md) 提供快集、切空间分解和谱传递。其可选的 `SmoothDynamicsErgodic.BundleSpectrum` 复用 Castro 依赖自带的 `ErgodicTheory` 子集，避免重复注册同名模块。将来与整篇论文合并时，应统一 `ErgodicTheory` 来源，原论文的熵模块还需要更完整的依赖。
- 论文原工程 `TheoremA-Geometry-Lean4` 的 `InvariantGraphs/Leaves.lean`、`InvariantGraphs/Spectrum.lean`、`InvariantGraphs/Projection.lean` 按原文件纳入，已逐字节比对。本包独立于原论文工程。
- [验证记录](verification/) 给出构建、公理检查、逐模块重放及依赖导入调整的摘要。
