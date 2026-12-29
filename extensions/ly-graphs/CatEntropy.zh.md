# 第 6 节　猫映射上两张图的快熵与精确维数

[sharp_entropy](TheoremBBridge/ExampleSharpEntropy.lean) 给出了阈值介于零与底空间扩张指数之间时的快熵公式。对每一张图，知道所选垂直指数以上的一个快熵值，就能确定 Haar 推前测度的精确维数。两张图的垂直谱相同，快熵发生变化的位置却不同。

## 模型与结论

取 [猫映射](../pesin/PesinBridge/ExampleCat.lean) $T(x_1,x_2)=(2x_1+x_2,x_1+x_2)\pmod 1$，令 $m$ 为二维环面上的 Haar 概率，$\lambda=(3+\sqrt5)/2$。设 $1<a<b<\lambda$。在实射影平面的仿射图中，两个斜积及其连续不变截面为

$$
\begin{aligned}
F_i(x,v)&=(Tx,\operatorname{diag}(a,b)v+e_i\varphi(x)),\qquad
\varphi(x)=\cos(2\pi x_1),\\
u_c(x)&=-\sum_{n\ge0}c^{-n-1}\varphi(T^nx),\qquad
g_i(x)=(x,e_i u_c(x)).
\end{aligned}
$$

第一轴对应 Lean 的 `false` 和 $c=a$，第二轴对应 `true` 和 $c=b$。记 $\nu_i=(g_i)_*m$，$\Gamma_i=g_i(\mathbb T^2)$。[两套斜积](TheoremBBridge/ExampleGlobal.lean) 在整个射影丛上都是光滑微分同胚，仿射图中纤维迭代的导数给出的垂直指数集合均为 $\{\log a,\log b\}$。[图测度](TheoremBBridge/ExampleHaarGraphs.lean) 的支集为 $\Gamma_i$，每个正迭代都遍历。维数与快叶均使用最大值乘积距离，纤维采用[秩一投影矩阵诱导的距离](TheoremBBridge/ExampleMetric.lean)，在截面所处的紧仿射块上与坐标距离双 Lipschitz 等价。

写 $A=\log\lambda$，$B=\log c$，$\theta=B/A$。固定 $i$，存在唯一的 $r=r_i$ 满足 $A-B\le r<A$ 和下列快熵公式。对每个 $0<t<A$ 及每个实数 $v$，

$$
\operatorname{HasFastEntropy}(\nu_i,F_i,t,v)
\iff (t<B\ \land\ v=A)\ \lor\ (B<t\ \land\ v=r).
$$

底空间在整个区间的快熵都是 $A$。因此当 $\log a<t<\log b$ 时，第一张图损失 $A-r_1>0$，第二张图保留 $A$，见 [entropy_separation](TheoremBBridge/ExampleHaarPair.lean)。即使 $t$ 等于未选中那条轴的指数，分段公式仍适用。当 $\log b<t<A$ 时，上述结果没有比较 $r_1$ 与 $r_2$ 的大小。阈值 $t=0$ 和 $t=A$ 也不在结论范围内。

[graph_exact](TheoremBBridge/ExampleExact.lean) 给出 $\nu_i$ 的精确维数

$$
D_i=2+\left(\frac1B-\frac1A\right)(A-r)
   =1+\frac rA+\frac{A-r}{B}.
$$

这里 `Exact` 断言对 $\nu_i$ 几乎每个 $z$，当 $\rho\downarrow0$ 时 $\log\nu_i(B(z,\rho))/\log\rho\to D_i$，并且满测度集和正测度集的 Hausdorff 维数下确界都等于 $D_i$。[局部维数](../../SmoothDynamics/LocalDimension.lean) 使用开球，闭球给出同一极限。[lowerHD](../../SmoothDynamics/GraphDimension.lean) 按正测度 Borel 集取下确界，借助可测包络也给出所有正外测度集的下界。结合下文对图测度的下界，每个 $m(S)>0$ 的集合都满足

$$
2<D_i\le\dim_H g_i(S)\le\dim_H\Gamma_i\le\dim_B\Gamma_i=3-\theta.
$$

[上下盒维数](TheoremBBridge/ExampleHolderDimension.lean) 在这里相等。将 $D_i\le\dim_H\Gamma_i$ 与[图的 Hausdorff 维数上界](TheoremBBridge/ExampleUpperHausdorff.lean) 合用，推出 $r\ge A-B$。其中 $D_i=3-\theta$ 等价于 $r=A-B$。是否取等仍需另证，满支集也不足以推出 $D_i=\dim_H\Gamma_i$。

## 快熵的定义与临界值

对动力系统 $(f,\mu)$，记 $d_n(z,w)=d(f^{-n}z,f^{-n}w)$。[快叶](../pesin/InvariantGraphs/Projection.lean) $W_t(z)$ 要求存在 $s>t$ 和 $C\ge0$，使充分大 $n$ 上 $d_n(z,w)\le Ce^{-sn}$。[闭管](../pesin/PesinBridge/Tube.lean) $U_{t,R}(z)$ 要求每个 $n\ge0$ 都有 $d_n(z,w)\le Re^{-tn}$。

[从属条件](../pesin/PesinBridge/GraphSubordinate.lean) 要求存在同一个满测度 Borel 集 $S$，使几乎每个 $z$ 都有某个 $R(z)>0$ 满足

$$
U_{t,R(z)}(z)\cap S\subseteq\{w\in S:\ell(w)=\ell(z)\}\subseteq W_t(z).
$$

[HasFastEntropy](../pesin/PesinBridge/PartialEntropy.lean) 要求至少存在一个取值于标准 Borel 空间的可测从属标号 $\ell$，满足 $\sigma(\ell)\subseteq f^{-1}\sigma(\ell)$，且**每一个**这样的标号都给出同一个实数

$$
\sup_e H_\mu\big(e\circ\ell\circ f\mid\ell\big),
$$

其中 $e$ 遍历[有限值可测编码](../pesin/PesinBridge/FiniteRate.lean)。这里比较的是固定阈值的条件熵。仓库另有 [FastEntropy](TheoremBBridge/FastEntropy.lean) 供谱旗标使用，两者的输入和定义不同。

在 $t=B$，[边界定理](TheoremBBridge/ExampleBoundary.lean) 排除了所有从属标号。沿扩张线 $E_u x=x+\frac u2(1,\lambda-2)$，Hölder 上界使任意正半径的临界管都含有一小段截面。严格快跟踪却要求

$$
|u_c(E_u x)-u_c(x)|\le\frac{\pi}{\lambda-c}|u|.
$$

由振荡下界和连续性，对每个 $\delta>0$，区间 $(-\delta,\delta)$ 内都有违反此界的有理参数。对任何预先给定的满测度集，Haar 平移不变性和有理数的可数性保证对 $m$ 几乎每个 $x$，所有 $g_i(E_qx)$（$q\in\mathbb Q$）都在该集内。故同一批中心的每个临界管都含有逃出快叶的点。此处 `HasFastEntropy` 对任何实数都不成立，不能把端点赋为零或某一侧的极限。

## 熵损失与维数公式的证明

**底空间条件测度。** [底划分](TheoremBBridge/ExampleHaarPartition.lean) 的典型原子沿扩张线有正有限参数长度 $L(x)$，其 Haar 条件律为[归一化长度](TheoremBBridge/ExampleHaarLaw.lean)。下一步原子的条件质量为 $L(Tx)/(\lambda L(x))$。取负对数得到 $A+\log L(x)-\log L(Tx)$。[一步信息公式](TheoremBBridge/ExampleHaarEntropy.lean) 利用信息非负性证明其可积且均值为 $A$，无需预设 $\log L$ 可积。

**快关系的细化。** 对同一扩张线上的 $x,y$，考虑[极限](TheoremBBridge/ExampleHaarDefect.lean)

$$
\Delta_c(x,y)=\lim_{n\to\infty}c^n\big(u_c(T^{-n}y)-u_c(T^{-n}x)\big).
$$

相邻项之差受公比 $c/\lambda<1$ 的几何级数控制。由[平移级数](TheoremBBridge/ExampleSeries.lean) 可知，$\Delta_c(x,y)$ 是实际高度差减去快提升要求的平移量。当 $B\le t<A$，[图上快跟踪](TheoremBBridge/ExampleHaarTracking.lean) 等价于 $\Delta_c=0$。以原子内可测选取的一点为原点，用 $\Delta_c$ 细分底标号并记录过去，得到[递增细标号](TheoremBBridge/ExampleHaarCode.lean)。当 $B<t<A$ 时，将它与投影复合即得到[图测度的从属标号](TheoremBBridge/ExampleHaarLift.lean)。

对几乎每个 $x$，满足 $\Delta_c(x,y)\ne0$ 的 $y$ 构成的集合有[正的底条件质量](TheoremBBridge/ExampleHaarDifference.lean)。细原子的条件律集中在 $\Delta_c(x,y)=0$ 上，故两种条件律不同。[熵比较](TheoremBBridge/ExampleHaarLoss.lean) 给出严格损失，而 $t<B$ 时底原子本身即可提升。[改变阈值](TheoremBBridge/ExampleEntropyCut.lean) 时，截面上两点的快关系在 $B<t<A$ 内保持不变，因而整个区间共用一个 $r$。这一论证允许截面外的快叶随阈值变化。

**维数下界。** [selected_gain](TheoremBBridge/ExampleGain.lean) 在轨道时间窗中比较底原子与细原子，把熵损失 $A-r$ 转为下界 $\operatorname{lowerHD}(\nu_i)\ge D_i$。[垂直增长估计](TheoremBBridge/ExampleVerticalBound.lean) 只需比较截面上的点，仿射递推的系数是 $c$，换回射影距离时逐步产生的比值在乘积中相消。这说明第一张图也能使用 $B=\log a$。

**匹配的局部维数上界。** 取 $B<\tau<A$，再取 $\tau<t<A$。由 [sharp_cut](TheoremBBridge/ExampleWindowCut.lean) 得到底空间阈值 $t$ 的标号 $p$ 及其对应于图上阈值 $\tau$ 的细化 $q$。记 $P_n$ 为给定 $p(x)$ 时集合 $\{y:p(T^ny)=p(T^nx)\}$ 的[条件质量](../../SmoothDynamics/ConditionalCylinder.lean)，用 $q$ 同样定义 $Q_n$。[柱集概率](TheoremBBridge/ExampleConditionalRate.lean) 满足 $n^{-1}\log P_n\to-A$ 和 $n^{-1}\log Q_n\to-r$。令 $j=\lfloor\theta n\rfloor$。以 $q\circ T^j$ 为条件时，第 $n$ 步底原子的质量为 $Q_n/Q_j$。

对 $0<s<A$ 和 $\varepsilon>0$，在几乎处处最终进入的[可测块](TheoremBBridge/ExampleLineBlocks.lean) 上，深度 $j$ 的细原子使用快跟踪的线性界，深度 $n$ 的底原子使用 $\theta$ 次 Hölder 界，两者在图上可用[同一半径](TheoremBBridge/ExampleJointRadius.lean) $O(e^{-s\theta n})$ 控制。[条件质量比较](TheoremBBridge/ExampleCylinders.lean) 利用例外集测度的可求和性得到损失因子 $e^{-\varepsilon n}$。[沿稳定方向加厚](TheoremBBridge/ExampleStableTransfer.lean) 再贡献一个半径因子。令 $\rho_n=e^{-s\theta n}$，对几乎每个中心 $z=g_i(x)$，存在 $C,K>0$，使充分大 $n$ 上

$$
\rho_n e^{-\varepsilon n}P_n Q_j
\le C\,\nu_i(\overline B(z,K\rho_n))Q_n.
$$

取对数后除以负的 $\log\rho_n$，在相邻几何半径间插值，得到上局部维数至多 $1+(A+\varepsilon-(1-\theta)r)/(s\theta)$。令 $s\uparrow A$、$\varepsilon\downarrow0$，该上界趋于 $D_i$。由[覆盖论证](TheoremBBridge/AmbientPointwise.lean)，正测度集的维数下界也给出几乎处处的下局部维数下界。两者合并即得[精确维数](TheoremBBridge/ExampleExactLimit.lean)。

上述结论针对指定猫映射和第一 Fourier 模式。[graph_properties](../pesin/PesinBridge/ExampleGraphs.lean) 验证了这两个实例所需的截面不变性、垂直谱、分离性和振荡估计。直接调用 `sharp_entropy` 时需提供这个结构及 $1<c<\lambda$，其中没有快熵或精确维数假设。单独调用 `graph_exact` 还需提供某个 $B<\tau<A$ 上的快熵 $r$ 及 $0\le r<A$，合并入口由 [entropy_law](TheoremBBridge/ExampleLaw.lean) 补齐。
