# 定理 D 中的中心圆和叶共轭

[联合入口](TheoremBBridge/CLJoint.lean) · [中心圆的定义](TheoremBBridge/CLFlat.lean) · [叶共轭的定义](TheoremBBridge/CLShadowWindow.lean) · [维数结论](TheoremDWindow.lean)

`LedrappierYoung.Vertical.theoremD_center_circles` 把中心圆、强弧和图测度定理放在同一个扰动邻域内。中心圆的切线、局部曲面的中心方向、中心指数的积分方向和射影图使用同一条 $L_1$。构造圆及叶共轭时无需给定概率测度。

## 输入和各项结论

给定 [`HyperbolicBlock`](TheoremBBridge/CUHyperbolic.lean) $A=\begin{pmatrix}a&b\\c&d\end{pmatrix}$，其中各项为整数，$\det A=\pm1$，且 $|\operatorname{tr} A|>1+\det A$。在三维环面 $M$ 上，坐标 $0,2$ 属于二维底环面，坐标 $1$ 属于圆纤维。[模型](TheoremBBridge/CUTorusDescent.lean) 为

$$
g(x_0,x_1,x_2)=(ax_0+bx_2,\ x_1,\ cx_0+dx_2)\pmod 1 .
$$

存在 $\varepsilon>0$，使每个满足 [`Near A f ε`](TheoremBBridge/TorusWindow.lean) 的 $C^2$ 微分同胚 $f$ 都有下列结论。`Near` 要求对每个 $x$ 同时有 $d(fx,gx)<\varepsilon$ 及 $\|D_x f-D_x g\|<\varepsilon$，其中微分按平直等距标架比较。由于底空间紧，这等价于映射与导数组成的一阶喷射落在相应开球内。没有要求二阶导数之差小于 $\varepsilon$。

| 联合入口中的字段 | 数学含义 |
| --- | --- |
| `L` 与 `hL` | 三条[不变切线](TheoremBBridge/SpectrumVolumeLine.lean) $L_0,L_1,L_2$，分别对应稳定、中心与不稳定方向。每点附近有在该点连续的非零局部生成向量，微分将各线送入像点的对应线。 |
| `LineFrame` | [标架](TheoremBBridge/SlopeLines.lean)的三列分别是三条线上的单位向量。因此三条线构成直和。[标架与逆标架](TheoremBBridge/SlopeAngle.lean)的算子范数均有统一上界。此字段没有要求所选单位列的符号随点连续。 |
| `CenterCircles` 与 `Center.Straightens` | 同一族参数曲线给出自由圆作用，且有一个同时拉直所有叶的同胚。下文分别说明两个断言。 |
| `StrongArcs` 与联合连续性 | [不稳定弧和稳定弧](TheoremBBridge/SlopeArcs.lean)经过各自的起点。两族都关于起点和参数联合连续。每族有一个统一正半径，在相应闭参数区间上单射、$C^1$、单位速度，分别切于 $L_2,L_0$。$f^{-1}$ 将不稳定弧送入像点的不稳定弧，$f$ 对稳定弧满足相应包含。 |
| `Filled` 的两个实例 | 对[每个提升点](TheoremBBridge/SurfacePair.lean)和每一族强弧，都有一个经过该点的[局部浸入](TheoremBBridge/VerticalTangency.lean)。参数化在原点为 $C^1$，微分单射。投影后局部含有相应强弧，提升中局部含有切于 $L_1$ 的[中心短曲线](TheoremBBridge/VerticalSheet.lean)。给定原点任意小的曲面参数邻域，当起点参数和弧参数都充分接近零时，上述两种短弧分别落在该邻域的相应像内。入口未指定全局曲面，也未要求短曲线的参数与圆作用的参数相同。 |
| `RateWindow` 及正、负两支 | 每个概率测度都有速率比较。维数和振荡结论另用遍历性、绝对连续性和非零中心指数，见末节。 |

## 中心圆的定义

设 $u_x(t)$ 表示联合入口中记为 `c x t` 的中心曲线。下列字段在 [`CenterCircles`](TheoremBBridge/CLFlat.lean) 和 [`CircleFlow`](TheoremBBridge/CLCircle.lean) 中分开表述。

- `continuous`、`origin`、`law` 给出联合连续的实参数作用，$u_x(0)=x$，$u_{u_x(s)}(t)=u_x(s+t)$。
- `action` 给出联合连续的 $\Phi_x:\mathbb R/\mathbb Z\to M$。`lift` 断言 $\Phi_x([t])=u_x(t)$，`zero`、`add` 给出圆作用律，`embedded` 断言每个 $\Phi_x$ 是闭嵌入。因此 $u_x(t)=u_x(s)$ 当且仅当 $t-s\in\mathbb Z$，每条轨道的最小正周期都等于一。
- `smooth`、`tangent`、`regular` 断言每条实参数曲线 $u_x$ 为 $C^2$，速度属于 $L_1$ 且处处非零。参数是提升的中间特征坐标增量，周期一不表示弧长一。光滑性以实参数曲线陈述，圆商上的嵌入字段使用拓扑定义。
- `first`、`second` 分别给出标架速度 $V(x,t)=Q_{u_x(t)}^{-1}\dot u_x(t)$ 和 $\partial_tV(x,t)$ 对 $(x,t)$ 的联合连续性。没有假设或推出关于起点 $x$ 的横向可微性。
- `forward`、`backward` 共同给出 $f(\operatorname{range}u_x)=\operatorname{range}u_{fx}$。在叶内允许重新选取时间参数，因而没有要求 $f(u_x(t))=u_{fx}(t)$。

## 叶共轭的定义

在标准环面上记 $v(t)=(0,[t],0)$。`Center.Straightens` 要求存在同一个同胚 $D:M\to M$，满足

$$
\forall x,t,\quad D(u_x(t))=D(x)+v(t),\qquad
\forall x,\ \exists \tau\in\mathbb R,\quad D(fx)=g(Dx)+v(\tau).
$$

第一式保持圆作用的时间参数。第二式允许动力学在每个圆上有位移，未给出连续的实值位移选择，也未断言 $D\circ f=g\circ D$。把两个式子合起来看，令 $q(x)=(x_0,x_2)$，便有 $qDf=AqD$。若 $qD(x)=qD(y)$，则 $D(y)=D(x)+v(t)$ 对某个 $t$ 成立，第一式及单射性给出 $y=u_x(t)$。反向包含直接由第一式得到。故 $qD$ 的纤维恰好是中心圆。这个连续满射从紧空间映到 Hausdorff 空间，因而是商映射，叶空间上的动力学与原二维矩阵作用共轭。这是上述两个字段的数学解释，Lean 入口直接给出两个等式，没有另选一套叶空间坐标。

## 证明中的两侧加权轨道

在由单位特征向量组成的基中记 $F:\mathbb R^3\to\mathbb R^3$ 为扰动的提升，使用最大范数。设 $|r_0|<1,\ |r_1|=1,\ |r_2|>1$。逐行微分误差有统一上界 $\delta$，相邻模长间隙都大于 $3\delta$。在 $x$ 的双向轨道附近，给定初始中间坐标的改变量 $s$，寻找点 $y$ 使

$$
y_1-x_1=s,\qquad \sup_{n\in\mathbb Z}\rho^{|n|}\|F^n y-F^n x\|_\infty<\infty.
$$

取权与压缩常数满足

$$
\max\left\{\frac{1+|r_0|}2,\frac1{1+2\delta}\right\}<\rho<1-\delta,\qquad
K=\max\left\{\frac{|r_0|+\delta}{\rho},\rho+\delta,\frac{\rho^{-1}+\delta}{|r_2|}\right\}<1 .
$$

写 $d_n=\rho^{-|n|}$，$\lambda_n=d_{n+1}/d_n$，$x_n=F^nx$，$B_n(v)=d_n^{-1}(F(x_n+d_nv)-F(x_n))$。有界序列 $V$ 需满足

$$
B_n(V_n)=\lambda_n V_{n+1},\qquad V_{0,1}=s.
$$

坐标 0 用前一级更新，坐标 2 用后一级更新。中间坐标以第 0 级为起点，正、负时间分别向外更新。对反向更新的坐标 $i$，右端为

$$
\frac{\lambda_n V_{n+1,i}-\big(B_n(V_n)_i-r_i V_{n,i}\big)}{r_i}.
$$

[CLFixed](TheoremBBridge/CLFixed.lean) 证明这是压缩映射。[CLOrbit](TheoremBBridge/CLOrbit.lean) 得到唯一解，且 $\|V_n\|_\infty\le |s|$。令 $g_x(s)=x+V_0$。[CLGraph](TheoremBBridge/CLGraph.lean) 恢复整条轨道，尤其有

$$
\left(\frac{1+|r_0|}{2}\right)^n\|F^{-n}g_x(s)-F^{-n}x\|_\infty\le |s| \qquad(n\ge0).
$$

该式正是将中心曲线放入中心不稳定曲面的估计。反向系统给出另一族曲面。

## 正则性与唯一性

[CLLimit](TheoremBBridge/CLLimit.lean) 证明各固定时刻的解对逐点收敛的行映射连续。压缩常数一致，故可先取有限次迭代，再估计尾项。[CLSecant](TheoremBBridge/CLSecant.lean) 将曲线差商写成另一组加权方程的唯一解。取极限得到线性化方程。[CLTangent](TheoremBBridge/CLTangent.lean) 验证中间坐标归一为一的连续不变向量场 $p$ 也产生有界的线性化轨道，因此

$$
g_x'(s)=p(g_x(s)).
$$

[CLCenter](TheoremBBridge/CLCenter.lean) 汇总定理 D 所用的结论。此步只需 $C^1$ 提升。

[CLFlow](TheoremBBridge/CLFlow.lean) 和 [CLFoliation](TheoremBBridge/CLFoliation.lean) 给出流性质、动力学不变性和覆盖空间全局乘积。[CLIntegral](TheoremBBridge/CLIntegral.lean) 将速度有界的任意切曲线代入双向轨道估计，得到归一化积分曲线的唯一性。定义在 $\mathbb R$ 上的 $C^1$ 切曲线在每个紧参数区间上速度有界，因此整条曲线包含在一条中心叶中。

## 中心圆的周期与嵌入

在特征坐标中，把覆盖映射写成 $\pi$，设 $e=(0,\ell,0)$ 属于核，$\ell>0$，并且核内各向量的中间坐标都在 $\ell\mathbb Z$ 中。若 $r_1=1$，则 $F(x+e)-F(x)-e$ 属于核，且范数不超过 $\delta \ell$。由 [CLQuotient](TheoremBBridge/CLQuotient.lean) 取核内非零元素范数的正下界，再由 [CLTolerance](TheoremBBridge/CLTolerance.lean) 缩小扰动邻域，使 $\delta \ell$ 小于该下界，便有 $F(x+e)=F(x)+e$。两个时间方向都可迭代此式，故加权轨道的唯一性给出

$$
g_x(\ell)=x+e,\qquad g_x(t+\ell)=g_x(t)+e.
$$

[CLPeriod](TheoremBBridge/CLPeriod.lean) 证明这一点。[CLDescent](TheoremBBridge/CLDescent.lean) 由积分曲线唯一性推出 $g_{x+d}(t)=g_x(t)+d$ 对任意格向量 $d$ 成立。这允许用 $u(\pi x,t)=\pi g_x(t)$ 定义底空间的流。若 $u(\pi x,t)=u(\pi x,s)$，比较中间坐标得到 $t-s\in \ell\mathbb Z$。[CLCircle](TheoremBBridge/CLCircle.lean) 因而给出联合连续的自由圆作用，每条轨道在圆商上的参数化都是闭嵌入。动力学和逆动力学都把整条中心叶送至整条中心叶，叶内参数可以变化。

[CLAxis](TheoremBBridge/CLAxis.lean) 从整数双曲矩阵和原格基提取归一特征基。中间特征向量是原中间周期向量除以其长度，故 $\ell$ 正是该长度。标准环面给出 $\ell=1$。[CLCompact](TheoremBBridge/CLCompact.lean) 把这些结论与覆盖上的线场合并。

## 通过轨道匹配构造叶共轭

设 $T$ 为线性模型的提升。连续的小位移及覆盖核的离散性给出 $\sup_x\|F(x)-T(x)\|<\infty$，并且对每个格向量 $d$ 有 $F(x+d)=F(x)+T(d)$。为每个 $x$ 选取唯一的 $y$，使

$$
y_1=x_1,\qquad \sup_{n\in\mathbb Z}\rho^{|n|}\|T^ny-F^nx\|_\infty<\infty.
$$

构造使用同一压缩估计。这里 $B_n(v)$ 改为 $d_n^{-1}(T(x_n+d_nv)-F(x_n))$，其常数项有统一上界 $C$，对应不动点范数不超过 $C/(\rho(1-K))$。交换 $F,T$ 得到逆映射。逐时刻连续性使 $x\mapsto y$ 成为同胚，共同的格作用使它下降到底空间。匹配的唯一性给出上面叶共轭的两个等式。

[CLMatching](TheoremBBridge/CLMatching.lean) 建立非齐次方程解的连续性、唯一性和匹配同胚。[CLShadowWindow](TheoremBBridge/CLShadowWindow.lean) 把同胚降到底空间，并用这两个等式定义 `Center.Straightens`。

## 同一条中心线如何进入定理 D

[CLFlat](TheoremBBridge/CLFlat.lean) 的 `FlatQuotient.center_circles` 适用于满足角度条件的任意不变线。它由 [CJFrame](TheoremBBridge/CJFrame.lean) 沿曲线的二阶导数场和 [CJDescent](TheoremBBridge/CJDescent.lean) 的投影正则性推出底空间的 $C^2$ 曲线。曲线参数是特征坐标中的高度增量。物理标架中的速度处处非零，速度及其参数导数关于起点和时间联合连续。

[CLJoint](TheoremBBridge/CLJoint.lean) 将圆的角度阈值交给 [TheoremDFlatModel](TheoremDFlatModel.lean)，再取两个扰动半径的最小值。所选中心线 $L_1$ 同时出现在中心圆、两族局部曲面和射影图测度的结论中。中心圆的构造先于概率测度的选取，两种非零中心指数对应的维数结论分别使用各自的强弧族。

## 速率和维数结论的适用范围

记 $\lambda_i(x)=\|D_xf|_{L_i(x)}\|$，$\chi_i(\mu)=\int\log\lambda_i(x)\,d\mu(x)$。[`RateWindow`](TheoremBBridge/SlopeWindowRates.lean) 对每个概率测度给出

$$
\lambda_0(x)<\lambda_1(x)<\lambda_2(x),\quad
\lambda_0(x)<1<\lambda_2(x),\qquad
\chi_0(\mu)<2\chi_1(\mu)<\chi_2(\mu).
$$

前两组不等式对每个 $x$ 成立。最后一组中的 $\chi_i$ 按上面的积分定义，此处尚未要求测度不变。

再设 $\mu$ 对 $f$ 遍历且相对于三维 Hausdorff 测度绝对连续。令 $\phi(x)=(x,L_1(x))$、$\nu=\phi_*\mu$。在 [`PositiveConclusion` 和 `NegativeConclusion`](TheoremDWindow.lean) 中，$\chi_1>0$ 时使用 $f$，取 $a=\chi_2$。$\chi_1<0$ 时使用 $f^{-1}$，取 $a=|\chi_0|$。两支都取 $c=|\chi_1|$，于是 $0<2c<a$。$\chi_1=0$ 时几何构造仍成立，入口没有给出以下分形结论。

$$
\underline{\dim}_H\nu>3,\qquad
\underline{\dim}_{\mathrm B}\phi(M)\ge 3+c/a,\qquad
\lim_{r\downarrow0}\frac{\log\operatorname{osc}_{x,t}(r)}{\log r}=1-c/a.
$$

前两式分别是图测度的下 Hausdorff 维及图集的下盒维估计。第三式对每个固定 $c<t<a$ 在 $\mu$ 几乎处处成立。`arcOsc` 取对应时间方向上内在快叶球中，各点的中心线与球心处中心线之间的无向弦距离的上确界。转换为几何夹角另见 [TheoremDAngle](TheoremDAngle.lean)。

若再有 $0<\beta\le1$ 且 $f$ 满足 `IsContMDiffHolder` 的 $C^{2+\beta}$ 条件，[`StrictCenterResult`](CenterOrbits.lean) 和 [`IntrinsicCenterLaw`](TheoremDIntrinsic.lean) 给出图测度精确维。某个部分熵 $h_*$ 对 $(a-c,a)$ 内所有截点都相同，$(c,a-c)$ 内所有截点的部分熵均为 $a$，并有

$$
c\le h_*<a,\qquad
D_\nu=3+\left(\frac1{a-c}-\frac1a\right)(a-h_*),\qquad
3<D_\nu\le 3+c/a .
$$

上界取等当且仅当 $h_*=c$。精确维数属于 $\nu$，不能由此将整张图的 Hausdorff 维数也写成 $D_\nu$。
