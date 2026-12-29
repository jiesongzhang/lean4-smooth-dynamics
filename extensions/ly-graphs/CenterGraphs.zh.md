# 定理 D　环面扰动的中心线图

论文 *A nonuniform non-fractal invariance principle* 的 Theorem D（Center graphs）研究一个问题。沿强不稳定弧或强稳定弧移动很短的距离时，中心线会转过多大的角度？在下文的遍历性和绝对连续性条件下，若中心指数非零，记 $c$ 为中心指数的绝对值，$a$ 为所选强方向指数的绝对值。典型点处的角振荡指数为 $1-c/a$，整张图的下盒维数至少为 $3+c/a$。要计算沿图提升的概率测度的精确维数，还需知道一个部分熵。

最接近论文表述的入口是 [`theoremD_arc_length`](TheoremDArcLength.lean)。它直接使用弧长，结论对应原文的三项估计和测度维数公式（TeX 标签 `swrough`、`swexact`）。下表中的定理都在 `LedrappierYoung.Vertical` 命名空间内。

| 要查的结论 | Lean 入口 |
| --- | --- |
| 任意满足条件的强弧族上的无向夹角，以及两种时间方向的维数公式 | [`theoremD_arc_length`](TheoremDArcLength.lean) |
| 中心圆、叶共轭、两族强弧与局部曲面，同一满测集上的阈值一致收敛 | [`theoremD_final`](TheoremBBridge/CUFinal.lean) |
| 快叶球上的逐尺度 Hölder 估计与环境距离下的反例 | [`theoremD_holder`](TheoremBBridge/CUFinalHolder.lean) |
| 正测度开集上的下盒维数及小球内夹角违反 Hölder 界的比例 | [theoremD_local](TheoremDLocal.lean) |
| 已给出整数矩阵的迹条件和逐点扰动界时，按固定阈值读取结论 | [`theoremD_center_graphs`](TheoremDCenterGraphs.lean) |

## 从整数矩阵到同一组不变线

给定 $A\in\mathrm{GL}(2,\mathbb Z)$，要求复谱避开单位圆。[`spectral_iff`](TheoremBBridge/CUBlockSpectrum.lean) 证明这等价于 $|\operatorname{tr}A|>1+\det A$。令 $M=\mathbb T^3$，$g=A\times\mathrm{id}_{S^1}$。在[工程的坐标顺序](TheoremBBridge/CUTorusSplit.lean)中，$A$ 作用于第 $0,2$ 坐标，第 $1$ 坐标保持不动。

存在只依赖于模型的 $\varepsilon>0$。对于每个 $C^2$ 微分同胚 $f$，假设

$$
\max\left\{\sup_{x\in M}d(fx,gx),\quad \sup_{x\in M}\|D_x f-D_x g\|\right\}<\varepsilon .
$$

这里两处导数都写在环面的全局平直正交标架中。[`near_iff_firstJet`](TheoremBBridge/TorusWindow.lean) 把这个 $C^1$ 邻域写成 `firstJet` 的一致距离开球。二阶导数无需接近。同时调用前四个入口时，可取四个半径的最小值。

对每个这样的 $f$，存在唯一一组满足下述速率条件的有序[不变线](TheoremBBridge/SpectrumVolumeLine.lean)

$$
T_xM=L_0(x)\oplus L_1(x)\oplus L_2(x)
    =E^s_x\oplus E^c_x\oplus E^u_x.
$$

记 $\lambda_i(x)=\|D_x f|_{L_i(x)}\|$，$\chi_i(\mu)=\int_M\log\lambda_i\,d\mu$。[`RateWindow`](TheoremBBridge/SlopeWindowRates.lean) 给出

$$
\lambda_0(x)<\lambda_1(x)<\lambda_2(x),\qquad
\lambda_0(x)<1<\lambda_2(x),\qquad
\chi_0(\mu)<2\chi_1(\mu)<\chi_2(\mu).
$$

前两组对每个点成立，第三组对每个 Borel 概率成立，尚无需测度不变。[`RateWindow.unique`](TheoremBBridge/CUCanonical.lean) 确保各入口得到同一组线。唯一性只涉及这组三条线。

选取概率测度之前，`theoremD_final` 已给出切于 $L_1$ 的周期为 $1$ 的中心圆、将它们同时拉直到圆纤维的同胚、分别切于 $L_2,L_0$ 的两族强弧及相应的局部浸入曲面。`theoremD_arc_length` 还给出连续的单位中心向量场。构造细节见[中心圆和叶共轭](CLCenter.zh.md)及[环面几何与加权逆轨道](CUGeometry.zh.md)。

## 选定测度和时间方向

固定 $f$ 后，任取满足下列条件的 Borel 概率 $\mu$。定理没有断言每个扰动都存在这样的测度。

- $f$ 保持 $\mu$ 且对 $\mu$ 遍历。
- $\mu\ll\lambda$，其中 $\lambda$ 是环面上的[标准勒贝格概率](TheoremBBridge/CUTorusVolume.lean)，也等于[归一化的三维 Hausdorff 测度](TheoremBBridge/CUTorusHausdorff.lean)。原文的遍历光滑体积归一化后满足这项要求。
- $\chi_1(\mu)\ne0$。

令 $c=|\chi_1(\mu)|$。由符号决定动力系统 $T$、快指数 $a$ 和观察弧。

| 中心指数 | $T$ | $a$ | 强弧的切向 |
| --- | --- | --- | --- |
| $\chi_1>0$ | $f$ | $\chi_2$ | $L_2$，强不稳定 |
| $\chi_1<0$ | $f^{-1}$ | $\lvert\chi_0\rvert$ | $L_0$，强稳定 |

两种情形都有 $0<2c<a$。令 $\kappa=1-c/a$，则 $1/2<\kappa<1$。时间反转时仍使用原来的中心线。下列三个对象分别表示图映射、整张图和图测度。

$$
\Phi_c(x)=(x,L_1(x)),\qquad
\Gamma_c=\Phi_c(M),\qquad
\nu_c=(\Phi_c)_*\mu .
$$

[图映射](TheoremBBridge/VerticalGraph.lean) 取值于 $\mathbb P(TM)$。平直标架将射影切丛实现为 $M\times\mathbb{RP}^2$，工程已构造[五维光滑结构](TheoremBBridge/RealProjectiveTotal.lean)、[黎曼长度距离](TheoremBBridge/RealProjectiveMetric.lean)和[射影化微分模型](TheoremDProduct.lean)。令 $F=\mathbb P(DT)$，则 $F\circ\Phi_c=\Phi_c\circ T$。下面的部分熵属于 $(F,\nu_c)$，角振荡的典型点取自 $(M,\mu)$。

## 仅假设 $C^2$ 时的三项结论

**图测度的下 Hausdorff 维数与整张图的下盒维数** 满足

$$
\underline{\dim}_{\mathrm H}\nu_c>3,\qquad
\underline{\dim}_{\mathrm B}\Gamma_c\ \ge\ 3+\frac ca .
$$

[`lowerHD`](../../SmoothDynamics/GraphDimension.lean) 对所有正测度 Borel 集的 Hausdorff 维数取下确界。因此，每个有正 $\nu_c$ 测度的 Borel 集的 Hausdorff 维数都严格大于 $3$。[`lowerBoxDim`](../../SmoothDynamics/GraphPacking.lean) 考察用半径 $r$ 的闭球覆盖整个 $\Gamma_c$ 所需球数的增长率。

**无阈值的弧长角振荡** 使用任意符合 [`StrongArcs`](TheoremBBridge/SlopeArcs.lean) 的强弧族 $\gamma_x(s)$。存在统一的 $r_0>0$，使每条弧在 $[-r_0,r_0]$ 上都是单射的 $C^1$ 单位速度曲线，$\gamma_x(0)=x$，切向为表中指定的线。$T^{-1}$ 把这段弧送入以 $T^{-1}x$ 为中心的对应弧段。在平直标架中，为每条中心线 $L_1(y)$ 任取一个单位代表 $v(y)$。定义

$$
\theta(x,y)=\arccos|\langle v(x),v(y)\rangle|,\qquad
\omega_c(x,r)=\sup_{-r<s<r}\theta(x,\gamma_x(s)).
$$

弧参数是带符号的弧长，区间两端均不取。固定这样一族弧后，对 $\mu$ 几乎每个 $x$ 和所有单位代表的选法，充分小的 $r>0$ 都满足 $\omega_c(x,r)>0$，且

$$
\lim_{r\downarrow0}\frac{\log\omega_c(x,r)}{\log r}=\kappa .
$$

绝对值消去了向量的正负号。这里无需所选 $v$ 连续或可测。满测集允许依赖 $\mu$ 和弧族 $\gamma$，同一满测集适用于所有 $v$。

## 内在快叶球与 Hölder 指数

记 $B_t(x,r)$ 为 [`leafBall T t r x`](../pesin/PesinBridge/CLength.lean)。它由从 $x$ 出发的路径 $\eta$ 的终点组成。路径定义在 $[0,1]$ 上，Lipschitz 常数小于 $r$，还需满足逆轨道管的连续性。具体地，任给 $u\in[0,1]$ 和 $R>0$，当 $v\in[0,1]$ 充分接近 $u$ 时，对所有 $n\ge0$ 同时有

$$
d_M(T^{-n}\eta(v),T^{-n}\eta(u))\le R e^{-tn}.
$$

这一要求避免路径在浸入叶的不同分支之间跳转。

令 $\omega_{x,t}(r)=\sup_{y\in B_t(x,r)}\theta(x,y)$。[`simultaneous_angle`](TheoremBBridge/CUFinalAngle.lean) 将固定阈值的结论加强为一个满测集上的局部一致收敛。对 $\mu$ 几乎每个 $x$，任给紧集 $K\subset(c,a)$ 及 $\eta>0$，对所有充分小的 $r>0$ 和所有 $t\in K$ 同时有

$$
\left|\frac{\log\omega_{x,t}(r)}{\log r}-\kappa\right|<\eta .
$$

因而 $t$ 可在 $K$ 内随 $r$ 改变。[弧与叶球的比较](TheoremBBridge/ArcUnitCompare.lean) 只需固定一个 $t\in(c,a)$。在典型点处，存在常数 $B\ge1$，使所有充分小的 $r>0$ 都满足

$$
B_t(x,r/(B+1))\subseteq\gamma_x((-r,r))\subseteq B_t(x,Br).
$$

[半径缩放](TheoremBBridge/ArcUnitLimits.lean) 保持正的对数极限指数。[弧长公式](TheoremBBridge/ArcUnitSigns.lean) 由此去掉阈值参数。

[`theoremD_holder`](TheoremBBridge/CUFinalHolder.lean) 使用无向弦距离

$$
\delta(x,y)=\min\{\|v(x)-v(y)\|,\|v(x)+v(y)\|\}.
$$

[夹角比较](TheoremBBridge/ArcAngle.lean) 给出 $\delta\le\theta\le(\pi/2)\delta$。对 $\mu$ 几乎每个 $x$，[`SharpLeafExponent`](TheoremBBridge/CUFinalPower.lean) 中的两项估计对所有紧集 $K\subset(c,a)$ 同时成立。

- 任给 $\beta<\kappa$ 和 $\eta>0$，对所有充分小的 $r>0$、所有 $t\in K$ 和所有 $y\in B_t(x,r)$，有 $\delta(x,y)<\eta r^\beta$。
- 任给 $\beta>\kappa$ 和常数 $C$，对所有充分小的 $r>0$ 和所有 $t\in K$，均存在 $y\in B_t(x,r)$ 使 $\delta(x,y)>Cr^\beta$。这个点可以随 $r,t$ 改变。

同一满测集上还有环境距离的结论。任给 $\beta>\kappa$ 和 $C\ge0$，在 $x$ 的每个去心邻域内都能找到 $y$ 使 $\delta(x,y)>C d_M(x,y)^\beta$。取 $\beta=1$ 就排除了点态 Lipschitz 估计。$\beta<\kappa$ 时的上界仅适用于内在叶球。临界指数 $\beta=\kappa$ 处没有给出 Hölder 常数。

## 局部维数与典型点对的夹角

[theoremD_local](TheoremDLocal.lean) 的两个维数结论使用不同的集合条件。设 $\phi(x)=(x,E^c_x)$，$\Gamma=\phi(M)$，$\nu=\phi_*\mu$。

* 只要 $\mu(S)>0$，就有 $\dim_H\phi(S)>3$ 和 $\mathcal H^3(\phi(S))=\infty$。允许 $S$ 仅具正外测度。
* 若 $U$ 是 $\mu$ 正测度开集，则 $\underline{\dim}_{\rm B}\phi(U)\ge3+c/a$。若 $V$ 是 $\nu$ 正测度开集，亦有 $\underline{\dim}_{\rm B}(\Gamma\cap V)\ge3+c/a$。证明在开集内部[选取统一半径的中心](TheoremBBridge/LocalBoxPacking.lean)，再使用[内蕴弧的振荡](TheoremBBridge/LocalBox.lean)。光滑正体积对每个非空底开集都赋予正质量。

还有一个以全空间小球为分母的结论。任取 $3<d\le\underline{\dim}_H\nu$。对 $\mu$ 几乎每个 $x$，同时对每个 $\beta>3/d$ 与每个有限 $C>0$，

$
\lim_{r\downarrow0}
\frac{\mu\{y\in\overline B(x,r):
       \angle(E^c_x,E^c_y)>C\,\mathrm{dist}(x,y)^\beta\}}
     {\mu(\overline B(x,r))}
=1 .
$

特别地可取 $\beta=1$。此时几乎每个中心附近，满足任一固定 Lipschitz 界的点所占比例趋于零。上式使用环境度量。沿单条强弧的精确指数 $1-c/a$ 和这里保证结论的阈值 $3/d$ 来自不同的估计。

证明使用[紧单位向量上的射影距离上界](TheoremBBridge/GraphBound.lean)。满足 Hölder 界的点，其图像落在半径 $O(r^{\min(\beta,1)})$ 的图空间球内。选 $q<d$ 使 $q\min(\beta,1)>3$。在几乎每个图中心，该球的质量至多为 $O(r^{q\min(\beta,1)})$。底球质量对任意 $s>3$ 在几乎每个中心处[最终不小于常数乘 $r^s$](TheoremBBridge/ApproxFlat.lean)。取 $3<s<q\min(\beta,1)$，就得到[所需的密度极限](TheoremBBridge/LocalDensity.lean)。

## 再假设 $C^{2+\alpha}$ 时的精确维数

对每个 $0<\alpha\le1$，若原映射 $f$ 满足 `IsContMDiffHolder` 的二阶条件，即局部坐标中的二阶导数局部 $\alpha$-Hölder，则 [`StrictCenterResult`](CenterOrbits.lean) 和 [`IntrinsicCenterLaw`](TheoremDIntrinsic.lean) 同时成立。负中心指数时，这项附加正则性条件仍写在 $f$ 上。

存在一个最快方向的部分熵 $h_*$，满足 $c\le h_*<a$。对 $(F,\nu_c)$，[内在部分熵](../pesin/PesinBridge/PartialEntropy.lean) 随阈值 $t$ 取下列值。

$$
h_{\nu_c}(F,t)=
\begin{cases}
h_*,&a-c<t<a,\\
a,&c<t<a-c.
\end{cases}
$$

每个上述阈值都有递增从属分割。任取这种分割，给定当前标签后对下一步标签作[有限观测](../pesin/PesinBridge/FiniteRate.lean)，相应条件熵的上确界都是该阈值对应的数值。这两个区间给出射影化动力系统的部分熵。前节在底空间计算角振荡，使用整个 $(c,a)$，其中包含阈值 $a-c$。

图测度 $\nu_c$ 是精确维测度。对 $\nu_c$ 几乎每个 $z$，

$$
\lim_{r\downarrow0}\frac{\log\nu_c(B(z,r))}{\log r}
=D_\nu
=3+\left(\frac1{a-c}-\frac1a\right)(a-h_*).
$$

按正测度集和按满测度集定义的两种测度 Hausdorff 维数均等于 $D_\nu$，并且

$$
3<D_\nu\le3+\frac ca,\qquad
D_\nu=3+\frac ca\quad\Longleftrightarrow\quad h_*=c .
$$

[`CenterResult`](CenterSmooth.lean) 还给出条件维数判据。对于速率 $a$ 与 $a-c$ 的递增生成快分割，每个固定分割的条件测度在 $\nu_c$ 几乎每个中心处都是精确维测度，维数分别为 $d_1,d_2$。这些数与所选分割无关，且 $h_*=c$ 当且仅当 $d_2-d_1=1$。

哪些扰动会达到 $h_*=c$，仍是论文提出的问题。精确公式只计算 $\nu_c$ 的维数，整张图 $\Gamma_c$ 的 Hausdorff 维数是否等于 $D_\nu$ 仍需另证。中心指数为零时，前面的几何构造与速率比较仍成立，这些入口没有给出相应的分形维数和振荡公式。
