# Theorem D 的射影丛、中心图和局部几何

这组证明处理三维基底和五维射影切丛。设 $f$ 是紧连通无边界光滑黎曼流形 $M$ 上的微分同胚，$\mu$ 是遍历不变概率且 $\mu\ll\mathcal H^3$。总空间 $N$ 带紧光滑黎曼流形结构。各入口所需的正则阶数和连通性以 Lean 语句为准。下文采用正中心的时间方向。

## 线性模型附近的入口

[VerticalQuotient](TheoremBBridge/VerticalQuotient.lean) 中的 `ProjectiveModel.theoremD_lattice_sheets` 从一个给定的平坦商出发。用 $W$ 表示覆盖向量空间，$p:W\to M$ 表示投影，$Q_x:W\to T_xM$ 为光滑等距标架。[FlatQuotient](TheoremBBridge/FlatQuotient.lean) 要求 $p$ 是 $C^1$ 加法同态，$D_vp=Q_{p(v)}$，在原点为局部微分同胚，并要求商群减法为 $C^1$。模型 $A:W\to W$ 是可逆线性映射，满足 $p(v)=0\iff p(Av)=0$。给定由三个单位向量组成的特征基 $b=(e_0,e_1,e_2)$，满足

$$
A e_i=r_i e_i,\qquad |r_0|<1,\qquad r_1=1,\qquad |r_2|>1 .
$$

预先选定 $\varepsilon>0$。对每个 $C^2$ 微分同胚 $f$，只要

$$
d(f(p(v)),p(Av))<\varepsilon\ \ (\forall v\in W),\qquad
\|Q_{fx}^{-1}D_xf\,Q_x-A\|<\varepsilon\ \ (\forall x\in M),
$$

就得到三条连续不变线 $L_0,L_1,L_2$。对任一概率测度，线指数 $\lambda_i$ 满足 $\lambda_0<2\lambda_1<\lambda_2$，且一步伸长率 $v_i$ 满足 $v_0<v_1<v_2$ 和 $v_0<1<v_2$。这部分的构造见 [线性扰动与不变线](SlopeWindow.zh.md)。[TheoremDTorus](TheoremDTorus.lean) 用商上的小位移构造正反两个提升，控制沿中心高度的位移。[VerticalSheets](TheoremBBridge/VerticalSheets.lean) 也可用于已有提升的情形，此时线性模型只须满足 $|r_1|=1$。

对于 $\mu\ll\mathcal H^3$ 的遍历不变概率，若 $\lambda_1>0$，取 $(C,U)=(L_1,L_2)$，并设 $(c,a)=(\lambda_1,\lambda_2)$。若 $\lambda_1<0$，改用 $f^{-1}$，取 $(C,U)=(L_1,L_0)$ 和 $(c,a)=(-\lambda_1,-\lambda_0)$。在所选方向给定下述强弧族和局部盘，就有严格增维、下盒维界及振荡指数。再加上 $C^{2+\beta}$ 正则性，就有精确维数与内蕴快熵结论。两个方向的加强正则性都可按原映射 $f$ 表述。$\lambda_1=0$ 时这两个蕴含均不提供严格增维。

## 哪些结论用到了哪些正则性

| 入口 | 主要输入 | 结论 |
| --- | --- | --- |
| [VerticalVolume](TheoremBBridge/VerticalVolume.lean) 中的 `ProjectiveBundle.center_volume` | 基底 $C^{1+\alpha}$，两条连续不变线，$0<c<a$，$C^1$ 射影作用及其逆 | 基底熵、三条基底指数、两条垂直指数、垂直算子范数指数、五条图指数 |
| [TheoremDEndpoint](TheoremDEndpoint.lean) 中的 `ProjectiveModel.theoremD_endpoint` | $C^2$ 基底，$C^2$ 射影模型，$0<2c<a$，下述强弧与局部几何 | 图测度下 Hausdorff 维数严格大于 3，整图下盒维至少 $3+c/a$，中心线振荡指数为 $1-c/a$ |
| [VerticalTheoremD](TheoremBBridge/VerticalTheoremD.lean) 中的 `ProjectiveModel.center_result` | $C^2$ 基底，两条连续不变线，$0<2c<a$，射影作用满足 `ChartHolder` | 精确维数公式及两个端点的刻画 |
| [VerticalHolderLift](TheoremBBridge/VerticalHolderLift.lean) 中的 `ProjectiveModel.center_result_holder` | $C^{2+\beta}$ 基底，$0<\beta\le1$，$C^2$ 射影模型，两条连续不变线，$0<2c<a$ | 自动得到所需的图上正则性和精确维数公式 |
| [VerticalArc](TheoremBBridge/VerticalArc.lean) 与 [TheoremDLines](TheoremDLines.lean) | 上一行的正则性，加上下述支配、强弧与局部几何 | 三个严格增益与振荡结论、精确维数公式、首层熵严格亏损。后一个入口还给出开区间内的内蕴快熵 |

$C^2$ 只保证 $Df$ 为 $C^1$。严格增益准则使用基底上的光滑快叶理论，图上只需一阶导数。精确维数公式使用图上的 Ledrappier–Young 理论，因而需控制图上导数的 Hölder 正则性。[VerticalTangent](TheoremBBridge/VerticalTangent.lean) 在切丛坐标内从基底的二阶 Hölder 正则性得到切映射的一阶 Hölder 估计。[VerticalPesin](TheoremBBridge/VerticalPesin.lean) 把正、逆两方向组织为 `C1PlusHolderDiffeo`。这里无须把基底加强到 $C^3$。

## 射影坐标和图

投影记为 $\pi:N\to M$，非零向量的射影点记为 $J(x,v)$。[VerticalModel](TheoremBBridge/VerticalModel.lean) 的 `ProjectiveModel` 要求 $J$ 在去零切丛上有相应阶数的光滑性，取值在正确的纤维，恰好识别同一直线的非零向量，并在每个射影点附近存在同阶光滑代表。由此推出 $\pi$ 的光滑性和实际的射影微分同胚

$$
F(J(x,v))=J(fx,D_xf\,v).
$$

[VerticalAtlas](TheoremBBridge/VerticalAtlas.lean) 给出标准坐标入口 `LineFibers.model`。每个纤维与 Mathlib 的 $\mathbb P(T_xM)$ 给定双射。用切丛局部平凡化，依次将三个坐标之一固定为 1，剩余两个参数构成仿射坐标。只需这些标准参数化在基点处为 $C^2$ 局部微分同胚。[VerticalAffine](TheoremBBridge/VerticalAffine.lean) 证明在任一源坐标中先乘局部导数矩阵，再除以目标非零主坐标，即得 $F$ 的坐标表达式。[VerticalMap](TheoremBBridge/VerticalMap.lean) 中的 `LineFibers.diffeo_map` 将该作用直接识别为 `Projectivization.map`。

[VerticalGraph](TheoremBBridge/VerticalGraph.lean) 从中心不变线 $C_x$ 构造连续截面 $\varphi(x)=J(x,v)$，其中 $0\ne v\in C_x$。它满足 $\pi\varphi=\mathrm{id}$ 和 $F\varphi=\varphi f$。记 $\nu=\varphi_*\mu$，$\Gamma=\varphi(M)$。精确维数与下 Hausdorff 维数针对 $\nu$，下盒维针对整张图 $\Gamma$。

## 从切线到五个指数

令 $U$ 为快线。积分按基底测度取，记

$$
a=\int\log\|Df|_U\|\,d\mu,\qquad
c=\int\log\|Df|_C\|\,d\mu.
$$

当 $0<c<a$ 时，基底的三个指数为 $a,c,-(a+c)$，熵为 $a+c$。垂直方向由 $D_vJ(x,v)$ 作用于横截向量得到。径向齐次性消除 $v$ 方向，光滑局部代表保证微分的核恰为这条直线。非中心纯方向 $w$ 的射影增长率等于其原增长率减去 $c$。证明先控制向量范数的比值，在正反时间用回访到统一有界块的轨道子列识别指数。两个不同增长率的非零向量张成垂直平面。细节见 [VerticalAction](TheoremBBridge/VerticalAction.lean)、[VerticalRates](TheoremBBridge/VerticalRates.lean)、[VerticalPlane](TheoremBBridge/VerticalPlane.lean) 和 [VerticalCenter](TheoremBBridge/VerticalCenter.lean)。

因此垂直指数恰为 $a-c$ 和 $-(a+2c)$，垂直限制算子的范数指数为 $a-c$。在 $2c<a$ 时图上的五个指数按降序排列为

$$
a,\quad a-c,\quad c,\quad -(a+c),\quad -(a+2c).
$$

这一步没有把垂直谱、稳定指数、熵、旗标或截面导数的失真界作为假设。投影的满秩性也由射影模型推出。

## 精确维数和严格增益

首层快熵记为 $h$。精确维数公式给出

$$
D=3+\left(\frac1{a-c}-\frac1a\right)(a-h),\qquad
c\le h\le a,\qquad 3\le D\le 3+c/a.
$$

局部几何给出的振荡指数小于 1，故图测度严格增维，$h<a$。上端点 $D=3+c/a$ 等价于 $h=c$。在 [TheoremDIntrinsic](TheoremDIntrinsic.lean) 的内蕴版本中，$a-c<t<a$ 时的快熵都等于 $h$，$c<t<a-c$ 时都等于 $a$。这个版本还要求总空间连通。

负中心时对 $f^{-1}$ 采用相同的证明。原来的最慢线变成逆映射的快线，$a$ 和 $c$ 分别取原最慢指数和中心指数的绝对值。强弧和局部小片也必须使用对应的时间方向。[TheoremDNegative](TheoremDNegative.lean) 中的正则性要求施加于逆映射。

## 强弧和角度

[TheoremDLines](TheoremDLines.lean) 给定三条有连续局部生成元的不变线 $L_0,L_1,L_2$，并取 $C=L_1$，$U=L_2$。记 $v_i(x)=\|D_x f|_{L_i(x)}\|$。逐点要求 $v_0<v_1<v_2$ 且 $1<v_2$。同时给出光滑等距平凡化 `SmoothFrame`，即固定范数空间和各切空间之间的线性等距同构，正逆两向满足一阶光滑条件。[SlopeConstruct](TheoremBBridge/SlopeConstruct.lean) 从支配和紧性建立统一受控的同时标架。

无向中心观测用固定空间中一对相反的单位向量表示。它们的 Hausdorff 距离等于两种符号下弦长的最小值。[VerticalChord](TheoremBBridge/VerticalChord.lean) 利用射影丛的局部光滑代表和紧性，证明该弦长至多是图上距离的一个常数倍。[SlopeScale](TheoremBBridge/SlopeScale.lean) 处理常数缩放，因此无需在模型中指定角度比较常数。对每个固定的 $c<t<a$，几乎处处有

$$
\lim_{r\downarrow 0}\frac{\log\omega_t(x,r)}{\log r}=1-\frac ca,
$$

其中 $\omega_t$ 是无向中心观测在基底内蕴快叶球内相对于中心的振荡。这里每个阈值各有自己的满测集。

[ArcParameter](TheoremBBridge/SlopeParameter.lean) 要求一族连续选取的局部强弧，统一的参数半径、单射性和 Lipschitz 上界，以及逆像的可微参数变换。[UnitSpeed](TheoremBBridge/SlopeUnitSpeed.lean) 要求逆像参数仍在该区间，弧的速度为单位快切向量。这里的连续选取指入口另列的联合连续性。振荡估计从这些输入导出逆向收缩与斜率比较。

## 如何去掉给定的后向块和典型性

[VerticalSupported](TheoremBBridge/VerticalSupported.lean) 中的 `supported_patch` 构造旧接口中的可测集 $G$、`BackwardBlock` 和 `CenterArc.Patch`。它所用的 `HasLocalPatches` 只要求某个 $0<t<c$ 下，在不能被零测集排除的一批中心处，有任意小的内蕴快叶球容纳 [LocalPatch](TheoremBBridge/VerticalPatch.lean)。这次截取的是二维中心不稳定叶，与振荡结论所用的一维强不稳定叶不同。

1. [VerticalDisk](TheoremBBridge/VerticalDisk.lean) 用两个正方向给出快盘维数下界，再用反向扩张的慢方向排除第三维。由此得到该快盘恰为二维。
2. [VerticalTube](TheoremBBridge/VerticalTube.lean) 把中心点的后向乘积下界传给整个小管。所用事实是 $\log v_1$ 一致连续，在管内每步的对数损失可控制在 $c/4$。稍小的管落在 $\mu$ 限制于同一个后向块的支撑中。
3. [VerticalDensity](TheoremBBridge/VerticalDensity.lean) 使用快分割条件测度与叶面 Hausdorff 测度的等价性。任一预先固定的 $\mu$ 满测集在几乎每个中心的某个小管中都有满 $\mathcal H^2$ 测度。取该集合为中心乘积有正指数的点集。
4. [VerticalPatch](TheoremBBridge/VerticalPatch.lean) 用平面参数化的 Lipschitz 逆把零面积例外集拉回到参数平面。只需提升中心线的一步乘子的绝对值等于 $v_1$，符号不限。结合上一项的支撑结论，得到用于证明振荡下界的典型小片。

上述中间入口的局部几何仍有具体内容。提升映射须覆盖基底，沿选定的单位中心方向具有给定的一步导数作用，某一线性高度函数的每步位移有界，且中心方向与水平面一致横截。二维图中要有中心微分方程的局部解及其正则提升，并有中心曲线、强曲线的横截图表示，含斜率、沿中心的曲率、强弧参数速度和斜率与角距离的比较。这些假设分别用于中心弧的长度增长界、平面上的 Grönwall 反证和横截图相交估计。小片本身不需要提供测度支撑或典型点假设。

## 从每个选定中心的一张图出发

[VerticalPlanar](TheoremBBridge/VerticalPlanar.lean) 中的 `planar_patches` 由 `HasPlanarDisks` 构造 `HasLocalPatches`。每个选定的中心只需一张图。参数化在原点是 $C^1$ 浸入，且在原点附近落在一个后向管中，即对某个 $b>0$ 及 $R<\infty$，邻近点 $y$ 满足

$$
d(f^{-n}x,f^{-n}y)\le R e^{-bn}\quad(n\ge0).
$$

$R$、$b$ 和参数邻域均可随中心变化。用可数个有理阈值选出共同的 $0<t<\min(b,c)$。[VerticalNear](TheoremBBridge/VerticalNear.lean) 将上述界和原点处的连续性转为内蕴快叶拓扑的连续性。[VerticalImmersion](TheoremBBridge/VerticalImmersion.lean) 从严格微分近似证明原点附近的逆 Lipschitz 界。

[VerticalCone](TheoremBBridge/VerticalCone.lean) 取固定线性高度 $z$ 和横坐标 $u$，中心单位向量记为 $e$。斜率为 $u(e)/z(e)$。其对无向弦长的 Lipschitz 界直接来自横截性。[VerticalCurves](TheoremBBridge/VerticalCurves.lean) 的中心弧是在覆盖空间中按高度参数化的 $C^2$ 曲线，要求有一致二阶界，且投影与小盘图形一致。沿曲线求导得到上述斜率及其方向导数界。横截强弧用另一个坐标作参数，要求斜率、弧长参数速度有界，且投影确实给出选定的强弧。

[VerticalGerm](TheoremBBridge/VerticalGerm.lean)、[VerticalFlow](TheoremBBridge/VerticalFlow.lean) 和 [VerticalLocal](TheoremBBridge/VerticalLocal.lean) 从单条曲线的条件构造全部成对横截图形和缩小矩形上的中心流。中心解按初始值分别选取，证明不需要它们唯一，也不需要选取对初始值连续。参数矩形缩小后，斜率界保证从中间半区出发的解在所需时间内留在矩形中。

## 当前入口的局部几何

[StrongArcs](TheoremBBridge/SlopeArcs.lean) 给定一族弧 $\alpha_x(s)$。所有弧均在同一个 $[-r,r]$ 上单射、$C^1$、单位速且切于 $U$，满足 $\alpha_x(0)=x$ 和

$$
f^{-1}\bigl(\alpha_x([-r,r])\bigr)\subseteq \alpha_{f^{-1}x}([-r,r]).
$$

主定理另要求 $(x,s)\mapsto\alpha_x(s)$ 联合连续。以下的 $f$ 指已经选定的时间方向。[SlopeGeometry](TheoremBBridge/SlopeGeometry.lean) 从强弧条件构造逆向参数和相应的一步速度估计。

[VerticalSheet](TheoremBBridge/VerticalSheet.lean) 的 `HasSheets` 要求在一批正外测度的点 $x$ 上分别给出局部盘 $G:\mathbb R^2\to W$。这些盘和参数不必随 $x$ 可测地选取。精确条件如下。

1. $p(G(0))=x$。$G$ 在原点附近是 $C^1$ 的。$D_0G$ 的像在 $Q_x$ 下包含 $C_x$ 和 $U_x$。
2. 对每个参数原点的邻域 $S$，当 $(q,s)$ 充分接近 $(0,0)$ 时，$\alpha_{p(G(q))}(s)$ 落在 $p(G(S))$ 中。
3. 盘上有中心弧族 $\gamma_q(s)$。在 $(0,0)$ 附近有 $\gamma_q(0)=G(q)$，每条弧关于 $s$ 是 $C^2$ 的，且 $Q_{p(\gamma_q(s))}\gamma'_q(s)\in C_{p(\gamma_q(s))}$。对每个原点邻域 $S$，所有充分靠近 $(0,0)$ 的 $(q,s)$ 满足 $\gamma_q(s)\in G(S)$。要求 $\gamma'_0(0)\ne0$，并要求 $\gamma_q(s),\gamma'_q(s),\gamma''_q(s)$ 仅在 $(0,0)$ 这个点关于 $(q,s)$ 联合连续。对横向参数没有求导要求。

### 从局部盘到坐标图

令 $z$ 为特征基中间一行的对偶坐标，$u$ 为所选强方向的对偶坐标。[VerticalWindow](TheoremBBridge/VerticalWindow.lean) 将不变线对特征方向的接近转为齐次锥条件。中心向量满足 $|u(v)|\le |z(v)|/3$，强向量满足 $|z(w)|\le |u(w)|/3$，两个右端对非零向量均为正。[VerticalTransform](TheoremBBridge/VerticalTransform.lean) 据此证明 $q\mapsto(z,u)(G(q)-G(0))$ 的微分可逆，利用逆函数定理在小盘上得到坐标图。

[VerticalJet](TheoremBBridge/VerticalJet.lean) 和 [VerticalReparam](TheoremBBridge/VerticalReparam.lean) 将中心弧改用高度参数。若原参数的速度和加速度是 $v,w$，令 $N(v)=v/z(v)$，则新速度为 $N(v)$，新加速度为 $D_vN(w/z(v))$。[VerticalFamily](TheoremBBridge/VerticalFamily.lean) 用这一公式在原点附近得到共同二阶界。局部逆的定义区间由原速度的高度下界给出。缩小区间并光滑延拓，得到`CenterTrace` 所需的全局 $C^2$ 函数。[VerticalGerms](TheoremBBridge/VerticalGerms.lean) 还证明只需局部图的芽，可测延拓的选择不影响证明。

[VerticalLiftedArc](TheoremBBridge/VerticalLiftedArc.lean) 将强弧的集合包含转为覆盖空间中的连续提升，再用投影的满秩微分证明提升可微。[VerticalInverse](TheoremBBridge/VerticalInverse.lean) 由 $u$ 坐标导数绝对值的正下界和中值定理得到单射及统一的逆参数区间。[VerticalGraphTrace](TheoremBBridge/VerticalGraphTrace.lean) 证明新坐标中的强弧斜率至多为 $1/3$，原弧长参数的导数也有界。[VerticalGraphs](TheoremBBridge/VerticalGraphs.lean) 将这些结果合成 `HasImmersedDisks`。

### 从浸入到后向管

[VerticalOrient](TheoremBBridge/VerticalOrient.lean) 用正高度选取中心单位向量，[VerticalFlat](TheoremBBridge/VerticalFlat.lean) 从实际提升和标架微分推出带符号的一步系数，其绝对值就是中心伸长率。无向观测与这个定向选择无关。

[VerticalPast](TheoremBBridge/VerticalPast.lean) 先在典型中心 $x$ 上使用中心后向乘积的下界。由 $\log(v_1\circ f^{-1})$ 一致连续，可选定 $\delta>0$ 使得只要 $y$ 与 $x$ 的后向轨道在时刻 $0,\ldots,n-1$ 的距离至多为 $\delta$，就有

$$
\left(\prod_{j=1}^n v_1(f^{-j}y)\right)^{-1}
\le k(x)e^{-cn/4}.
$$

[VerticalTrace](TheoremBBridge/VerticalTrace.lean) 从中心和强弧经过同一参数点的事实，识别参数平面上 $(1,g)$ 和 $(b,1)$ 两个方向在盘微分下的像。二者分别落在中心线和强线上，且 $|g|,|b|\le1/3$。由 $v_1\le v_2$ 和 [VerticalDirectional](TheoremBBridge/VerticalDirectional.lean) 的二维估计，整个盘的逆迭代微分也受常数乘 $e^{-cn/4}$ 控制。

[VerticalPropagation](TheoremBBridge/VerticalPropagation.lean) 对 $n$ 作强归纳，在同一参数小球内沿径向线段积分。估计第 $n$ 步时只用到了前 $n-1$ 步的接近性，因此在这个小球上对所有时间都得到 $d(f^{-n}x,f^{-n}y)\le\delta e^{-cn/4}$。[VerticalGeometry](TheoremBBridge/VerticalGeometry.lean) 的 `HasImmersedDisks.contracted` 据此导出 `HasPlanarDisks`，[VerticalNatural](TheoremBBridge/VerticalNatural.lean) 进一步接入局部小片和支撑论证。

## 尚须构造的对象

最外层定理仍要求给定平坦商和等距标架、兼容的五维射影丛模型，以及所选方向的强弧族和局部盘。强弧的存在、联合连续性、局部盘的存在及盘内中心弧的二阶正则性，都需要额外的几何构造。原稿中具体环面与射影丛实例也须接到这些结构。非零中心指数是选用相应结论的条件。线性扰动范围内的三条不变线、支配间隙、正反提升、盘的坐标与收缩、后向块、垂直谱、角度比较、振荡和维数结论已有上述推导。
