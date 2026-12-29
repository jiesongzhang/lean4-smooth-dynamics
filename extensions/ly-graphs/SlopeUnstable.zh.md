# 定理 D 的强不稳定弧从哪里来

[覆盖空间上的结论](TheoremBBridge/SlopeUnstableTorus.lean) · [弧的精确接口](TheoremBBridge/LiftedStrongArc.lean) · [商空间上的结论](TheoremBBridge/ArcQuotient.lean) · [三条不变线](SlopeWindow.zh.md)

## 对应原证明中的哪一步

定理 D 的几何论证沿强不稳定叶比较中心线。正中心情形使用 $f$ 的强不稳定叶，负中心情形改用 $f^{-1}$ 的强不稳定叶。原证明中，取一段强叶、沿它以弧长移动、将弧段向后迭代都是几何操作。形式化时，这些操作需要共同半径、连续依赖、切向量、单位速度和逆像包含等可以直接调用的结论。

这里针对平直商空间和线性乘积模型附近的微分同胚，直接构造所需的强叶。证明采用加权的逆轨道方程，也称 Lyapunov–Perron 方法。它只处理一维强方向，避免了引用一般部分双曲系统的完整叶层理论。它与[三条不变线的压缩构造](SlopeWindow.zh.md)有不同的未知量。前者求两条真实轨道之间的位移，后者求切丛中的方向。

## 入口与输入

`LedrappierYoung.Vertical.FlatQuotient.strong_graphs` 的输入分为两层。

1. 固定全局等距标架 $Q$、平直商投影 $\pi:W\to M$、模型线性算子 $A$、有序单位特征基 $b$ 和特征值 $r_i$。设 $e_i=b\mathbf e_i$，则 $Ae_i=r_i e_i$，$|r_0|<1=|r_1|<|r_2|$。这里允许非正交基和负特征值。
2. 获得统一的 $\varepsilon>0$ 后，给出 $C^2$ 微分同胚 $f$ 和连续不变线 $L$。要求标架下 $Df$ 与 $A$ 的算子距离、$L$ 与 $\mathbb R e_2$ 的无向弦距离在各点都小于 $\varepsilon$。另给出一对互逆的 `FlatLift`，两者的投影均为 $\pi$。

从 [`SmoothFrame.exists_split`](TheoremBBridge/SlopeWindowCreate.lean) 可在更小的导数邻域得到合适的 $L$。从 [`FlatQuotient.lifts`](TheoremBBridge/FlatLifts.lean) 可在基映射的 $C^0$ 邻域构造所需的提升。后一步还使用可逆线性模型及模型对中心高度的保持性。

`strong_graphs` 的输出是 `Nonempty (LiftedStrongArc Q B.proj S.F L)`。其中 $S.F$ 表示逆向提升。整个构造无需测度、遍历性或关于中心指数符号的假设。

## 一、把非线性问题写成有界序列方程

在特征基坐标中使用最大范数。令 $F=b^{-1}\widetilde f b$，其中 $\widetilde f$ 是正向提升，$G=F^{-1}$。在足够小的邻域中，对某个 $\delta>0$ 以及所有 $v,w$ 有

$$
|(F(v)-F(w))_i-r_i(v_i-w_i)|
\le\delta\|v-w\|_\infty,\qquad
3\delta<|r_2|-1 .
$$

[`bounds_of_narrow`](TheoremBBridge/SlopeUnstableModel.lean) 用沿线段的微分估计从导数条件推出该不等式。选取

$$
\rho=\frac{1+|r_2|}{2},\qquad
K=\max\left(\frac{1+\delta}{\rho},
            \frac{\rho+\delta}{|r_2|}\right)<1.
$$

固定 $x$ 和目标强坐标差 $s$。要找点 $y$ 使 $y_2-x_2=s$，且逆轨道位移以至少 $\rho^{-n}$ 的速度衰减。令

$$
X_n=\rho^n(G^ny-G^nx),\qquad
B_n(v)=\rho^{n+1}\bigl(F(G^{n+1}x+\rho^{-(n+1)}v)-F(G^{n+1}x)\bigr).
$$

于是 $B_n(X_{n+1})=\rho X_n$ 且 $(X_0)_2=s$。缩放以后，前述误差界对每个 $B_n$ 仍用相同的 $\delta$。

在有界序列的上确界范数下，定义下列映射，其中 $i=0,1$ 表示两个较慢的坐标。

$$
\begin{aligned}
(TX)_{n,i} &= B_n(X_{n+1})_i/\rho,\\
(TX)_{0,2} &= s,\\
(TX)_{n+1,2} &=
\frac{\rho X_{n,2}-
       \bigl(B_n(X_{n+1})_2-r_2X_{n+1,2}\bigr)}{r_2}.
\end{aligned}
$$

慢坐标的 Lipschitz 常数至多为 $(1+\delta)/\rho$。强坐标的常数至多为 $(\rho+\delta)/|r_2|$。故 $T$ 有唯一不动点 $X(x,s)$。[`step_bound`](TheoremBBridge/SlopeUnstableFixed.lean) 和 [`orbit_lip`](TheoremBBridge/SlopeUnstableOrbit.lean) 还给出

$$
\|X(x,s)-X(x,t)\|_{\infty}\le |s-t|,\qquad
\|X_n(x,s)\|_\infty\le|s|.
$$

Lean 用 `ℕ →ᵇ Coeff` 表示有界序列，`Coeff` 是带最大范数的 `Fin 3 → ℝ`。

## 二、唯一性给出整条曲线和逆像包含

设 $\Gamma_x(s)=x+X_0(x,s)$。由 $F$ 可逆，递推式保证

$$
X_n(x,s)=\rho^n\bigl(G^n\Gamma_x(s)-G^nx\bigr).
$$

反过来，若 $\sup_n\rho^n\|G^ny-G^nx\|_\infty<\infty$，则 $y=\Gamma_x(y_2-x_2)$。这个双向刻画给出三个重要性质。

| 性质 | 精确结论 |
| --- | --- |
| 强坐标是参数 | $\Gamma_x(s)_2=x_2+s$，且 $\|\Gamma_x(s)-\Gamma_x(t)\|_\infty=|s-t|$ |
| 换起点 | $\Gamma_{\Gamma_x(s)}(t)=\Gamma_x(s+t)$ |
| 向后迭代 | 存在 $t$ 使 $G\Gamma_x(s)=\Gamma_{Gx}(t)$ 且 $|t|\le |s|/\rho$ |

对应 [`graph_trajectory`、`graph_unique`、`graph_norm`、`graph_recenter`、`graph_back`](TheoremBBridge/SlopeUnstableGraph.lean)。此处的参数是特征基的第三坐标差。一般的 $b$ 并不保持长度，后面还要单独处理弧长。

## 三、为什么可以对曲线求导

改变 $x$ 时，$G^nx$ 对 $x$ 的依赖可能随 $n$ 迅速变坏。直接要求整条有界序列在上确界范数中连续会引入额外困难。这里有两步。

**先在每个固定层求极限。** 从零序列迭代 $m$ 次。第 $n$ 层的结果只涉及有限层的输入，所以各层映射逐点收敛，并有统一的 Lipschitz 界时，该结果也收敛。距不动点的误差至多为 $K^m|s|$，与 $n$ 和底点无关。先选 $m$ 控制这个误差，再用有限次迭代的连续性，得到 [`orbit_tendsto`](TheoremBBridge/SlopeUnstableLimit.lean)。由此推出 $(x,s)\mapsto\Gamma_x(s)$ 联合连续。

**再把差商写成同类方程。** 对 $h\ne0$，序列 $(X(x,s+h)-X(x,s))/h$ 满足强坐标参数为 $1$ 的方程，其第 $n$ 层映射为

$$
v\longmapsto\frac{B_n(X_{n+1}(x,s)+hv)-B_n(X_{n+1}(x,s))}{h}.
$$

这个映射仍满足相同的压缩估计。对固定 $n,v$，它趋于 $DB_n(X_{n+1}(x,s))v$。应用上一步得到 [`orbit_deriv`](TheoremBBridge/SlopeUnstableTangent.lean)。在 $s=0$ 处，这个线性化恰好是 $DF(G^{n+1}x)$。用换起点公式即可写出

$$
\Gamma_x'(s)=P(\Gamma_x(s)),\qquad P(x)_2=1,\qquad \|P(x)\|_\infty=1.
$$

线性化方程仍有统一压缩常数，因而 $P$ 连续。见 [`cont_field`、`graph_deriv` 和 `graph_C1`](TheoremBBridge/SlopeUnstableSmooth.lean)。

## 四、确认切向量就是给定的强方向

[`tangent_tolerance`](TheoremBBridge/SlopeUnstableData.lean) 用模型的对偶坐标证明 $L$ 落在第三坐标占优的锥内，并从导数和方向误差推出 $L$ 上逐点扩张严格大于 $1$。

把 $L$ 的提升归一化为 $p(x)_2=1$，此时 $\|p(x)\|_\infty=1$。不变性给出 $DF(x)p(x)=c(x)p(Fx)$。第三行的误差界推出 $|c(x)|\ge |r_2|-\delta>\rho$。因此

$$
Z_n=\left(\prod_{j=1}^n\frac{\rho}{c(G^jx)}\right)p(G^nx)
$$

是线性化方程的有界解，满足 $(Z_0)_2=1$。由唯一性，$P(x)=p(x)$。对应 [`field_eq`](TheoremBBridge/SlopeUnstableField.lean) 和 [`lifted_field`](TheoremBBridge/SlopeUnstableTangentLine.lean)。这一步保留了 $c$ 的符号，允许映射翻转强方向。

## 五、回到实际弧长和商空间

等距标架中的实际速度为 $v_x(s)=\|bP(\Gamma_x(s))\|$。它连续，并有与 $x,s$ 无关的正下界 $1/(1+\|b^{-1}\|)$。定义

$$
\ell_x(t)=\int_0^t v_x(s)\,ds,\qquad
A_{b x}(s)=b\Gamma_x(\ell_x^{-1}(s)).
$$

[`length_arc`](TheoremBBridge/SlopeUnstableLength.lean) 证明 $\ell_x$ 是严格递增满射，逆函数连续依赖起点与参数，且 $A$ 的速度恒为 $1$。向后迭代把曲线送到对应的曲线上，而逆微分沿切线的范数至多为 $1$。对送过去的带符号弧长参数求导再应用中值定理，得到 [`length_back`](TheoremBBridge/SlopeUnstableBack.lean) 的结论

$$
\widetilde f^{-1}(A_p(s))=A_{\widetilde f^{-1}p}(t),\qquad |t|\le |s|.
$$

换提升也不会改变投影。若 $\pi(bx)=\pi(by)$，则所有平移 $v$ 都有 $\pi(b(x+v))=\pi(b(y+v))$。由导数的提升公式，$G(x+v)-G(x)$ 与 $G(y+v)-G(y)$ 关于 $v$ 的微分相等，且都在原点取零。故两者相等。迭代这个等式，再用有界逆轨道的唯一性，得到 $\Gamma_x(s)-x=\Gamma_y(s)-y$。因两条曲线相差常向量，弧长参数也相同。见 [`deck`](TheoremBBridge/SlopeUnstableLift.lean)、[`graph_fiber`](TheoremBBridge/SlopeUnstableField.lean) 和 [`of_length`](TheoremBBridge/SlopeUnstableArc.lean)。

最后，[`projected_arcs`](TheoremBBridge/ArcQuotient.lean) 利用商投影的局部单射性和弧长控制，在底空间取得统一的嵌入半径。反向情形通过[模型取逆与特征基重排](TheoremBBridge/ArcReverse.lean)归约到同一构造。

该结果提供强弧及其几何性质。关于包含这些弧的二维局部图盘和图盘中的中心曲线，仍须核对相应定理 D 入口的独立假设。
