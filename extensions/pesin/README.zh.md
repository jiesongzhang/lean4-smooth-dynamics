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

[TheoremAPartitions.lean](PesinBridge/TheoremAPartitions.lean) 中的 `InvariantGraphs.theoremA_partitions` 从上述光滑性、遍历性、谱隙和连续不变截面假设出发，选取共同阈值 $0<\tau<a$，构造底空间和图测度的两个递增从属生成分割 $\xi,\zeta$。两者的从属性与生成性都不要求条件绝对连续性或熵上界。图上从属性在同一个满测 Borel 集内表述。

[TheoremADensity.lean](PesinBridge/TheoremADensity.lean) 中的 `InvariantGraphs.theoremA_density` 还给出标签空间上的可测核 $K$，在几乎每个原子上等于 $d_u$ 维 Hausdorff 体积的限制，质量有限且有局部满支撑。这里 $d_u$ 是快叶维数。提供下面两项几何输入后，定理给出条件密度和部分熵公式。记 $\nu=\phi_*\mu$，$\Delta=h_\mu(f,W_f)-h_\nu(F,W_F)$，则两边的部分熵均有限，$\Delta\ge 0$，并且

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

### 全局坐标模型中的快叶 holonomy

[AbsoluteHolonomy.lean](PesinBridge/AbsoluteHolonomy.lean) 中的 `SmoothDynamics.Pesin.absolute_continuity_gap_holonomy` 可以独立调用。考虑固定原点的非自治微分同胚序列，作用在 $E_u\times E_s$ 上。原点处导数分块对角，快块最小伸长率至少为 $e^a$，慢块范数至多为 $e^b$，导数及其逆在原点一致有界。正逆映射的非线性余项的 Lipschitz 常数和正向导数的 $\beta$-Hölder 常数均不超过 $\delta$，其中 $0<\beta\leq1$。完整定义见 [GapSequence.lean](PesinBridge/GapSequence.lean)。

当 $\max(0,b)<t<a$ 且 $\delta$ 足够小时，任意两张平行横截面 $\{u\}\times E_s$ 和 $\{v\}\times E_s$ 之间存在唯一的快叶 holonomy $H$。记 $P_n$ 为向过去迭代 $n$ 步，$H(x)=y$ 当且仅当 $\sup_{n\geq0}e^{tn}\|P_n(u,x)-P_n(v,y)\|$ 有限，此时上确界至多为 $\|u-v\|$。$H$ 是同胚。给定 $\|u-v\|$ 的上界，同一组参数下的所有序列共用一个常数 $J$，对任意 Haar 测度 $\kappa$ 和任意子集 $U$ 都有

$$
\kappa(H(U))\leq J\kappa(U),\qquad
\kappa(H^{-1}(U))\leq J\kappa(U).
$$

[SequenceZoom.lean](PesinBridge/SequenceZoom.lean) 取 $\max(0,b)<\sigma<t$，把时刻 $-n$ 的坐标乘以 $e^{\sigma n}$。两块的指数同时减去 $\sigma$，因而在 $b>0$ 时也能使用 Castro 的图变换和投影 Jacobian 估计。[GapPartner.lean](PesinBridge/GapPartner.lean) 在有限轨道段的最早时刻匹配慢坐标，再用锥估计与紧性得到全程配对。[GapHolonomy.lean](PesinBridge/GapHolonomy.lean) 和 [HolonomyLimit.lean](PesinBridge/HolonomyLimit.lean) 用有限时间比较证明唯一性和双向体积估计。

### 流形上的回访点与覆盖

[theoremA_packing](PesinBridge/TheoremAPacking.lean) 从下面的紧叶片族中选出正测度紧子族。[TrackedSubbox.lean](PesinBridge/TrackedSubbox.lean) 证明每张叶片的过去轨道都能在移动坐标中精确表示。每个固定深度都有有限开覆盖，覆盖中每一组邻近叶片可共用一个初始坐标和同一组轨道映射。

当 $\mu\ll\mathcal H^k$ 时，只要在一个参考层证明 [ReturnPacking](PesinBridge/RecurrentComparison.lean)，即可推出条件绝对连续性。对任意正测度紧中心集，在几乎每个水平参数上，所有充分大的深度都需要满足以下条件。

- 有限多个紧目标集的体积之和至少达到回访中心横向体积的一个固定正比例。
- 每组目标点与参考层上的标签能按 [PatchCover.lean](PesinBridge/PatchCover.lean) 配对。经同一个满足 $\|A-I\|\leq1/4$ 的仿射变换后，两端位于平行截面，配对点跟踪至指定深度。
- 在源截面上，包含所有符合有限时间跟踪条件的邻点的区域，其覆盖重数几乎处处有界。重数上界和体积比例允许依赖紧集与水平参数，须对深度一致。

[RecurrentSlices.lean](PesinBridge/RecurrentSlices.lean) 已证明有正测度的一组水平参数，使回访横向体积无穷多次超过同一正下界。比较映射及其行列式界也已经证明。从有限开覆盖得到所需的坐标对齐与重数控制仍待完成。补上下述切向数据后，`theoremA_packing` 还能给出条件密度、部分熵公式及饱和性判据。

### 从局部估计推出重数界

[TerminalComparison.lean](PesinBridge/TerminalComparison.lean) 中的 `FastBox.returnPacking_of_terminal` 已证明如下判据。在一个紧的回访切片上，取连续、对称、对角线上为零的函数 $d$。设每个中心 $x$ 的半径 $r$ 闭邻域都能在一组坐标中完成上述配对，源区域记作 $W_x$。当 $W_x$ 与 $W_y$ 相交时，只需在末端坐标 $z_x,z_y\in\mathbb R^k$ 中证明

$$
d(x,y)\le L\|z_x-z_y\|,\qquad \|z_x-z_y\|\le Lr .
$$

其中 $L$ 对深度一致，$r$ 可以依赖深度。[SeparatedCenters.lean](PesinBridge/SeparatedCenters.lean) 选出有限多个间距大于 $r$ 的中心，它们的闭邻域覆盖整个切片。[TerminalPacking.lean](PesinBridge/TerminalPacking.lean) 在半径 $Lr$ 的欧氏球中对间距大于 $r/L$ 的点计数，得到统一重数界。这条路线可以在体积求和中保留全部回访质量。

[TerminalOrbit.lean](PesinBridge/TerminalOrbit.lean) 对连续轨道映射族取 $d(x,y)=\max_{0\le i\le n}e^{-c(n-i)}\operatorname{dist}(P_i x,P_i y)$。[SlowCone.lean](PesinBridge/SlowCone.lean) 证明同一仿射截面上两点在深度 $i$ 的坐标差至多是深度 $n$ 处的 $e^{\ell(n-i)}$ 倍。因此 $\ell+\varepsilon\le c$ 时允许坐标 Lipschitz 界按 $B e^{\varepsilon(n-i)}$ 增长。在真实快叶片上，还须构造各闭邻域的局部配对和源区域的共同末端坐标，并为相交区域找到满足这些估计的相容轨道图。

### 用一族局部快叶片检验几何条件

[TheoremABox.lean](PesinBridge/TheoremABox.lean) 中的 `InvariantGraphs.theoremA_box` 在选定谱隙后，同时构造分割、叶体积核和一族快叶片。以下三个环节说明还需要在哪些地方使用动力学估计。

**公共坐标与 holonomy**　[FastBoxConstruction.lean](PesinBridge/FastBoxConstruction.lean) 从几乎处处存在的浸入快叶和闭管判据选出正测度紧集 $A$。在同一双 Lipschitz 坐标 $(p,\rho)$ 和紧窗口 $B$ 内，$q(x,u)$ 是经过 $x$ 的局部快叶片上水平坐标为 $u$ 的点。$q$ 在 $A\times B$ 上连续。在任一水平相交的两片在整个窗口内相同。这一步无需预先选取可测的整叶参数族。[BoxHolonomy.lean](PesinBridge/BoxHolonomy.lean) 构造紧标签集之间的同胚
$H_{s,u}(\rho(q(x,s)))=\rho(q(x,u))$，并证明固定 $s$ 后它随 $u$ 和源标签联合连续。

**横截面的零测集**　[正坐标密度](PesinBridge/SmoothVolumeClass.lean) 给出 $\mu$ 与 $\mathcal H^k$ 相互绝对连续。[LocalComparison.lean](PesinBridge/LocalComparison.lean) 证明以下任一估计足以推出基底条件测度对叶体积绝对连续。

- 从某一固定横截面出发，对几乎所有目标水平，holonomy 保持相应紧集的零测性。[BoxApproximation.lean](PesinBridge/BoxApproximation.lean) 给出两种验证方法，分别用具有有界 Jacobian 且漏掉的目标体积趋零的单射逼近，以及体积比和重数有界的有限覆盖。
- 记 $\nu=q_*(\mu|_A\times\mathcal H^{d_u}|_B)$，$T_r(z)$ 为 $A$ 中半径参数为 $R$ 的闭反向管与 $B(z,r)$ 相交的中心集。[AveragedTube.lean](PesinBridge/AveragedTube.lean) 证明，只要存在固定 $\beta,C>0$，使得在任意小的某些尺度 $r$ 上有
  $$\nu^*\{z:\mu^*(T_r(z))\le C r^{k-d_u}\}\ge\beta,$$
  就能由非奇异性和遍历性推出结论。好球心可以随尺度变化。沿一列趋零半径的平均估计也足够。[LowerBalls.lean](PesinBridge/LowerBalls.lean) 已证明所需的环境体积小球下界。

**切向 Jacobian**　仍需给出可测的 $\psi$，在几乎每条参数化快叶上逐点满足 $e^\psi$ 等于切向 Jacobian，以及一个正测度块上的正向估计。在该块上对每个 $z$、$w\in\mathrm{Tube}(z,r)$ 和 $j\ge0$ 要求

$$
|\psi(f^jz)-\psi(f^jw)|\le C e^{Dj}d(f^jz,f^jw)^\gamma.
$$

这里 $D$ 只需是固定正数。[BlockJacobian.lean](PesinBridge/BlockJacobian.lean) 用向过去的次线性等待时间，在更早的回访点起算正向估计，得到增长率小于 $\gamma\tau$ 的反向畸变界。[AtomBound.lean](PesinBridge/AtomBound.lean) 从面积公式、双 Lipschitz 界和条件绝对连续性证明 $\psi$ 可积。因此这个入口无需另设可积性或整条过去轨道上的畸变界。一般非一致情形的横向估计和切向数据仍待从原始假设导出。

### 条件密度公式的两个中间结论

1. [FastFubini.lean](PesinBridge/FastFubini.lean) 中的 `FastFubini` 要求每条快叶上 $d_u$ 维 Hausdorff 测度都为零的 Borel 集是 $\mu$ 零集。`fastFubini_of_plaque_chart` 给出一个充分条件。只需一个可测的乘积参数化，其乘积测度像与 $\mu$ 不互相奇异。几乎每个纵切片须落在一条快叶上，切片参数测度对同维 Hausdorff 测度绝对连续，切片映射的逆为 Lipschitz。切片间无需统一常数，也无需和分割标签相容。遍历性把这个局部结果推广到全空间。[TubeCountable.lean](PesinBridge/TubeCountable.lean) 在去掉一个零集后证明每条快叶只遇到可数多个标签，[FubiniAtoms.lean](PesinBridge/FubiniAtoms.lean) 据此推出 $\mu_x^\xi\ll K_{\xi(x)}$。
2. [VolumeJacobian.lean](PesinBridge/VolumeJacobian.lean) 中的 `VolumeJacobian` 要求可测可积的对数 Jacobian $\psi$、叶体积的一步换元公式，以及每个有界反向管内沿过去轨道的畸变控制。允许 Hölder 常数以 $e^{\varepsilon n}$ 增长，只需 $\varepsilon<\beta\tau$，对管内叶体积几乎处处成立即可。[FastArea.lean](PesinBridge/FastArea.lean) 利用 Castro 的面积公式，将换元问题化为核对 $e^\psi$ 与参数化快叶上的切向 Jacobian 相符。全局 Hölder 情形另有 `volumeJacobian_of_holder`。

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
- 这里的投影主定理针对不变图测度及 $a$ 大于所有垂直指数的情形。未对任意因子测度、任意阈值证明相同结论。中心处的局部微分同胚性质尚未传递到叶上每个点。
- 尚需从论文假设证明一项局部横向估计，并构造满足切向恒等式和正向块估计的可测对数 Jacobian。一般光滑情形的 Ledrappier–Young 公式以及正损失时的维数估计仍未完成。

## 验证结果

Lean 4.36.0。168 个扩展模块与 3 个论文模块，共 1651 项声明通过公理检查。允许的公理只有 `propext`、`Classical.choice`、`Quot.sound`。逐模块 `leanchecker` 重放全部通过。日志见 [构建](verification/build.txt)、[公理](verification/axioms.txt) 和 [重放](verification/replay.txt)。[依赖差异](verification/imports.txt) 每行记录调整的相对模块路径、原始 SHA-256 和调整后的 SHA-256。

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
