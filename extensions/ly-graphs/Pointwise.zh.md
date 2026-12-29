# 附录　同半径的相对局部维数与增益的内在性

[相对维数的夹逼](Relative.zh.md) 给出了两个测度的 Hausdorff 维数差的界。本节比较同一尺度上两个开球的质量。即使两个对数商各自的极限还未知，**它们的差**也可能有确定极限。

## 1　逐点结论与量词

采用 [TheoremBPointwise.lean](TheoremBPointwise.lean) 中 `LedrappierYoung.theoremB_pointwise` 的假设。$F:Y\to Y$、$T:X\to X$ 为紧黎曼流形上的微分同胚，正反向均为 $C^1$。正向导数在所用坐标图中分别满足正指数 $\beta,\alpha$ 的局部 Hölder 估计。$\nu,\mu$ 是 Borel 概率测度，$F$ 对 $\nu$ 遍历，$\pi:Y\to X$ 为 $C^1$ 浸没映射，即 $D\pi_y$ 处处满射，且

$$
\pi F=T\pi,\qquad \pi_*\nu=\mu.
$$

因此 $T$ 对 $\mu$ 也遍历。以下增益和谱重数由这些数据得到，无需另行假设两测度正合维。

正向与反向各有一组与切向谱相符的比较旗标 $P,Q$。记 $G=P.\mathrm{gain}+Q.\mathrm{gain}$，用 $m_Y,m_X$ 表示扩张与底空间的零指数重数。沿用前一附录的记号 $m=m_Y-m_X\ge0$。在 $0<r<1$ 时记

$$
q_\sigma(z,r)=\frac{\log\sigma(B(z,r))}{\log r},\qquad
\Delta_y(r)=q_\nu(y,r)-q_\mu(\pi y,r).
$$

两处 $B$ 均为各自空间的开球。对 $\nu$ 几乎每个 $y$，$y\in\operatorname{supp}\nu$ 且 $\pi y\in\operatorname{supp}\mu$，所以两个球在所有正半径上质量为正。这里的 $\Delta_y$ 恰是 [relativeSlope](TheoremBBridge/RelativeSlope.lean)。

定理给出的 `RelativePointwise` 表示，在同一个 $\nu$ 满测度集上，每个 $y$ 满足

$$
\begin{aligned}
&\forall a<G,\quad \text{充分小的 }r>0\text{ 上有 }a\le\Delta_y(r),\\
&\forall b>G+m,\quad \text{充分小的 }r>0\text{ 上有 }\Delta_y(r)\le b.
\end{aligned}
\tag{1}
$$

起始半径允许依赖中心和所选的严格界。等价地，

$$
G\ \le\ \liminf_{r\downarrow0}\Delta_y(r)
\ \le\ \limsup_{r\downarrow0}\Delta_y(r)\ \le\ G+m.
$$

这里先在相同半径上相减，再取下极限或上极限。主定理同时保留了前一附录中的 Hausdorff 维数界

$$
d_-(\mu)+G\le d_-(\nu)\le d_+(\nu)\le d_-(\mu)+G+m.
$$

其中 $d_-,d_+$ 分别按正测度 Borel 集、满测度集取 Hausdorff 维数的下确界。下面先说明如何消去两组球估计里依赖于点的半径倍数。

## 2　半径放缩只损失任意小的幂

设 $X$ 是紧度量空间，$\mu$ 是其任意 Borel 概率测度。设 $f:X\to\mathbb R^N$ 为有限维双 Lipschitz 嵌入，在目标上使用上确界范数，且

$$
\|f(x)-f(z)\|\le K\,d(x,z),\qquad
d(x,z)\le J\|f(x)-f(z)\|.
$$

定理中的底空间由有限组受控坐标图得到这样的嵌入，见 [FactorLocal.lean](TheoremBBridge/FactorLocal.lean)。本节不要求测度满足倍增条件。

### 2.1　任意给定的正半径列

固定 $b>0$ 和正半径列 $s_n$。由 [ae_ball_comparison](TheoremBBridge/BallComparison.lean)，存在 $C>0$，使得对 $\mu$ 几乎每个 $x$，充分大 $n$ 时

$$
\mu(B(x,b s_n))\le C(n+1)^2\mu(B(x,s_n)).
\tag{2}
$$

这里每次先固定半径列，结论中的零测例外集可以随之变化。

证明中取 $\delta=1/(2(J+1))$，用有限个半径为 $\delta$、中心为 $v_i$ 的开球覆盖 $\mathbb R^N$ 中半径 $Kb$ 的闭球。定义

$$
R_{i,n}(x)=\{y:\|f(y)-f(x)-s_n v_i\|<\delta s_n\}.
$$

$B(x,b s_n)$ 被这些集合覆盖，因为其中每一点的归一化位移 $(f(y)-f(x))/s_n$ 都在上述闭球内。若 $y\in R_{i,n}(x)\cap R_{i,n}(z)$，则

$$
d(x,z)\le J\|f(x)-f(z)\|\le 2J\delta s_n<s_n.
$$

因而固定 $i,n,y$ 后，能见到 $y$ 的全部中心都在任意一个这样的中心的 $s_n$ 球内。

具体地，记 $D_y=\{x:y\in R_{i,n}(x)\}$。交换积分次序得到

$$
\int \frac{\mu(R_{i,n}(x))}{\mu(B(x,s_n))}\,d\mu(x)
=\int\left(\int_{D_y}\frac{1}{\mu(B(x,s_n))}\,d\mu(x)\right)d\mu(y)
\le 1.
$$

分母为零的中心可略去。若 $\mu(D_y)>0$，则对 $x\in D_y$ 有 $\mu(B(x,s_n))\ge\mu(D_y)$，故内积分至多为 $1$。若 $\mu(D_y)=0$，内积分为零。由 Markov 不等式，质量比大于 $(n+1)^2$ 的例外集测度至多为 $(n+1)^{-2}$。求和并用 Borel–Cantelli，再对有限个 $i$ 一起取界，即得 (2)。Lean 中这一步复用了 [ae_weighted](TheoremBBridge/CountingTransfer.lean)。

### 2.2　所有充分小的半径，倍数可依赖于中心

[ae_dilation](TheoremBBridge/BallDilation.lean) 的结论为，对每个固定的 $\varepsilon>0$，

$$
\text{对 }\mu\text{ 几乎每个 }x,\quad
\forall c\in\mathbb R,\ \forall d>0,\quad
\mu(B(x,cr))\,r^\varepsilon\le \mu(B(x,dr))
\quad\text{对充分小的 }r>0\text{ 成立}.
\tag{3}
$$

先固定 $c,d>0$。记 $t_n=\exp(-n)$，在 (2) 取 $s_n=d t_{n+1}$ 和 $b=c\exp(1)/d$。当 $t_{n+1}\le r<t_n$ 时，球的单调性给出

$$
\begin{aligned}
\mu(B(x,cr))\, r^\varepsilon
&\le\mu(B(x,c t_n))\,t_n^\varepsilon\\
&\le C(n+1)^2\exp(-\varepsilon n)\,\mu(B(x,d t_{n+1}))\\
&\le\mu(B(x,dr)).
\end{aligned}
$$

最后一步对充分大 $n$ 成立。$c\le0$ 时左边为零。现在对所有有理数对 $c,d$ 且 $d>0$ 取满测度集的可数交。给定实数倍数，用稍大的有理数代替左边的 $c$，用较小的正有理数代替右边的 $d$，再用一次球的单调性。由此可以在选定中心后再选倍数，包括第 3 节中随 $y$ 变化的倍数。

## 3　在同一半径上比较

若扩张没有零指数，因子谱的包含关系保证底空间也没有零指数。[TangentComparison.relative_pointwise](TheoremBBridge/FactorLocal.lean) 在这一分支直接使用双曲情形的两个正合维数公式。它们的差为 $G$，因而 $\Delta_y(r)\to G$。

若扩张有零指数，则使用 [相对维数的夹逼，第 6 节](Relative.zh.md) 中的两种质量估计。对下列每个固定的严格指数，几乎每个 $y$ 都有相应的正倍数 $c$，使得充分小的 $r>0$ 满足

$$
\begin{aligned}
\nu(B(y,r))&\le\mu(B(\pi y,cr))\,r^s &&(s<G),\\
\mu(B(\pi y,cr))\,r^t&\le\nu(B(y,r)) &&(t>G+m).
\end{aligned}
\tag{4}
$$

两行可以取不同的倍数。第一行见 [TangentComparison.upper_ball](TheoremBBridge/FactorBall.lean)，第二行见 [relative_mass_lower](TheoremBBridge/RelativeLocalUpper.lean)。若扩张某方向的正指数列表为空，熵端点等式给出扩张与底空间的熵均为零，反向熵也为零。于是两个增益均为零，第一行可由投影的 Lipschitz 性以及 $r^s\ge 1$ 直接得到。

固定 $a<G$，取 $a<s<G$。在 (3) 中取 $\varepsilon=s-a$，把左球的倍数取为 (4) 第一行中的 $c$，右球的倍数取为 $1$。由于 $\pi_*\nu=\mu$，(3) 可在几乎每个 $\pi y$ 上应用，得到

$$
\nu(B(y,r))
\le\mu(B(\pi y,cr))\,r^{s-a}r^a
\le\mu(B(\pi y,r))\,r^a.
$$

固定 $b>G+m$，取 $G+m<t<b$。这次取 $\varepsilon=b-t$，左球倍数为 $1$，右球倍数为 (4) 第二行的 $c$，则

$$
\mu(B(\pi y,r))\,r^b
\le\mu(B(\pi y,cr))\,r^t
\le\nu(B(y,r)).
$$

两式取对数再除以 $\log r<0$ 时，**两个不等号都要反向**，所得恰是 $a\le\Delta_y(r)\le b$。先对有理数 $a,b$ 取满测度集的可数交，再利用有理数的稠密性得 (1) 中的全部实数界。见 [RelativePointwise.of_scaled](TheoremBBridge/RelativeSlope.lean)。

## 4　何时相对极限存在

### 4.1　垂直谱中的零指数

在 $y$ 处的垂直空间为 $\ker D\pi_y$。`verticalRates` 由正向增长率定义，$0$ 属于该集合的含义是存在 $0\ne v\in\ker D\pi_y$ 使

$$
\lim_{n\to\infty}\frac1n\log\|D(F^n)_yv\|=0.
$$

另一方面，`CenterRank` 记录的是双向增长率均为零的纯零指数空间的维数。不能仅凭某个向量正向增长率为零就断定它也有反向零增长率。

连接这两种判据的是 [ae_factor_spectrum](TheoremBBridge/SpectrumCore.lean)。在共同的正则点，$D\pi_y$ 将每个纯指数空间映满底空间的同指数空间，缺失的指数对应零空间。若 $v$ 是垂直向量，则 $\sum_\lambda D\pi_y v_\lambda=0$。由底空间分裂的直和性，每个分量 $v_\lambda$ 也垂直。非零向量的正向增长率是它的非零分量中最大的指数。因此，垂直向量能实现正向增长率 $0$，当且仅当某个非零的纯零指数向量垂直。结合零指数空间上的秩公式，

$$
\begin{aligned}
0\in\operatorname{verticalRates}(y)
&\ \Longleftrightarrow\ E_Y^0(y)\cap\ker D\pi_y\ne\{0\}\\
&\ \Longleftrightarrow\ m_Y>m_X.
\end{aligned}
$$

这正是 [CenterRank.vertical_zero_iff](TheoremBBridge/VerticalZero.lean) 的几乎处处结论。故垂直谱几乎处处不含零等价于 $m=0$，允许两个系统都有同样多的零指数。

### 4.2　局部极限与正合维数的双向传递

以下设垂直谱几乎处处不含零。此时 (1) 的两端相同。由 [RelativePointwise.limit](TheoremBBridge/RelativeSlope.lean) 得

$$
\lim_{r\downarrow0}\Delta_y(r)=G
\qquad\text{对 }\nu\text{ 几乎每个 }y.
\tag{5}
$$

该极限不要求 $q_\mu(\pi y,r)$ 已经收敛。在 (5) 成立且两点均在相应支撑上的同一个满测度集上，对所有实数 $s$ 有

$$
\lim_{r\downarrow0}q_\nu(y,r)=s+G
\quad\Longleftrightarrow\quad
\lim_{r\downarrow0}q_\mu(\pi y,r)=s.
\tag{6}
$$

证明只需分别在 $q_\nu=q_\mu+\Delta_y$ 和 $q_\mu=q_\nu-\Delta_y$ 中取极限。这里的支撑条件保证了 `HasLocalDimension` 所要求的球质量最终为正。

记 $\operatorname{Exact}(\sigma,s)$ 表示 $\sigma$ 几乎处处具有局部维数 $s$，且其上、下 Hausdorff 维数均为 $s$。形式定义中相应的维数值写作 `ENNReal.ofReal s`。任意固定 $s\in\mathbb R$ 都满足

$$
\operatorname{Exact}(\nu,s+G)
\quad\Longleftrightarrow\quad
\operatorname{Exact}(\mu,s).
\tag{7}
$$

从右向左，先用 $\pi_*\nu=\mu$ 把底空间的满测度性质拉回，再用 (6) 及局部维数恒定所蕴含的 Hausdorff 维数公式。从左向右，(6) 给出对 $\nu$ 几乎每个 $y$，底空间在 $\pi y$ 处的局部维数是 $s$。要把这个结论推给 $\mu$，先检查可数尺度

$$
\frac{1}{n}\log\mu(B(x,\exp(-n)))\longrightarrow -s.
$$

该收敛事件可测，因而可用推前关系。再用相邻指数半径夹住任意小半径，得到完整的局部维数极限和两个 Hausdorff 维数等式。见 [exact_of_image_points](TheoremBBridge/BowenPullback.lean) 及 [RelativePointwise.local_iff、RelativePointwise.exact_iff](TheoremBBridge/RelativeTransfer.lean)。

独立于 (7) 中任一侧是否成立，前一附录的 Hausdorff 维数夹逼已给出 $m=0$ 时 $\dim_{\mathrm H}\nu=\dim_{\mathrm H}\mu+G$。该等式本身不足以推出正合维数。若 $m>0$，(1) 给出的区间有正长度，单凭这一点也不能判定差的极限是否存在。

## 5　为什么增益与旗标和投影的选择无关

[GainIntrinsic.lean](TheoremBBridge/GainIntrinsic.lean) 单独证明了以下性质。调用下面的引理时可直接导入 `TheoremBBridge.GainIntrinsic`。这些引理以已有的 `TangentComparison` 为前提。该前提比仅给出一份满足抽象熵等式的数表更强，要求各层确实来自相应系统的切向谱和不稳定旗标，并按谱阈值对齐。第 1 节的假设提供这种比较的存在性。唯一性与可加性两个引理本身只使用紧度量空间的 Borel 概率测度、固定的 $C^1$ 流形和黎曼切丛结构、可测自同构，以及相应的切向比较见证。它们不另加遍历性、导数 Hölder 正则性或垂直谱条件。

### 5.1　末层条件维数只依赖于单个系统

固定带有相同度量、流形结构、动力和概率测度的一个系统。考虑两组切向谱和不稳定旗标，正指数层数分别为 $q,r$，维数列分别为 $\delta,\varepsilon$。

1. **谱值集合相同。** 在两组谱的共同正则点，第一组中的每个指数都有实现该增长率的非零切向量。第二组的正向增长率判据对同一向量给出第二组中的一个指数。由实数极限唯一性，这两个值相等。交换两组谱，得到 `TangentSpectrum.range_eq`。
2. **同一正指数处的条件维数相同。** 设两组谱在从零开始编号的 $i,j$ 处有相同正指数。取第一组旗标第 $i+1$ 层的快分割，它也满足第二组在这个指数处的快分割判据。两次使用 `UnstableFlag.intrinsic`，对几乎每个分割中心，同一个条件概率分别满足维数为 $\delta_{i+1}$ 和 $\varepsilon_{j+1}$ 的两个正合维数结论。在该条件概率下取一点使两个局部极限都成立，由极限唯一性得到 $\delta_{i+1}=\varepsilon_{j+1}$。这一步是 `UnstableFlag.dimension_at`。
3. **末层一致。** 如果没有正指数，两组旗标都取第零层，维数按定义为零。否则严格递减的谱序列使两组末层都对应最小正指数。由前两步，$\delta_q=\varepsilon_r$，即 `UnstableFlag.terminal_unique`。

下文以 $D^+(Y,\nu,F)$ 简记这个唯一的末层条件维数。Lean 通过 `IsTerminalDimension` 及其 `unique` 记录唯一性。这里的 $D^+$ 只表示旗标的末层条件维数，不表示整个环境测度的上 Hausdorff 维数。

### 5.2　同一对端点与塔式可加性

设 $P$ 是从 $(Y,\nu,F)$ 到 $(X,\mu,T)$ 的一个正向比较，扩张的正指数依次为 $\lambda_1>\cdots>\lambda_q>0$。记 $h_{\rm rel}=h_\nu(F)-h_\mu(T)$，第 $i$ 层的熵缺额为 $D_i=h_{\rm rel}+h_i^{\rm base}-h_i^{\rm up}$。当 $q>0$ 时增益定义为

$$
P.\mathrm{gain}=\frac{h_{\rm rel}}{\lambda_1}
+\sum_{i=1}^{q-1}\left(\frac1{\lambda_{i+1}}-\frac1{\lambda_i}\right)D_i.
$$

当 $q=0$ 时定义增益为零。分部求和使用 $D_0=h_{\rm rel}$、$D_q=0$ 以及逐层的熵与维数增量公式。底空间可能因谱对齐而出现重复层，但对齐的最后一个指标仍是底空间实际旗标的末层。这是 [Aligns.last](TheoremBBridge/Alignment.lean) 在 `TangentComparison.terminal_dimensions` 中的用途。由 [FactorFlag.dimension_identity](TheoremB.lean)，

$$
P.\mathrm{gain}
=P.\mathrm{up}.\delta(P.q)-P.\mathrm{base}.\delta(P.q)
=D^+(Y,\nu,F)-D^+(X,\mu,T).
\tag{8}
$$

任取同一对端点系统之间的两个因子映射，只要分别给出满足上述切向比较的旗标 $P,R$，由 (8) 得

$$
P.\mathrm{gain}=R.\mathrm{gain}.
$$

这就是 `TangentComparison.gain_unique`。可变化的是因子映射、对齐见证和所选旗标。两端的测度及动力必须保持相同。结论只比较增益，未断言不同映射给出的条件分割是同一个分割。

再设有第三个系统 $(Z,\rho,U)$，且三个比较见证分别为

$$
P:(Y,\nu,F)\to(X,\mu,T),\qquad
Q:(X,\mu,T)\to(Z,\rho,U),\qquad
R:(Y,\nu,F)\to(Z,\rho,U).
$$

这里 $Q$ 指塔中的第二个正向比较，区别于第 1 节的反向比较。中间系统在前两个见证中相同。在 (8) 中相加，两个 $D^+(X,\mu,T)$ 相消，得到

$$
R.\mathrm{gain}=P.\mathrm{gain}+Q.\mathrm{gain}.
$$

`TangentComparison.gain_comp` 要求三份比较见证均已给出。直接映射可以是两个因子映射的复合，也可以是端点间另一满足切向比较的映射。这个代数结论本身不负责从前两份见证构造第三份。若三个系统在反向也分别给出相应比较，则同一推理适用于逆动力，因而第 1 节的双向增益 $G$ 也沿塔相加。
