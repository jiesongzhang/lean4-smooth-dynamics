# 附录　长名字的横截性与双向条件维数相加

设 $T$ 为紧度量空间 $X$ 上的双 Lipschitz 自同胚，$\mu$ 为遍历不变概率。$A,B$ 分别表示 $T,T^{-1}$ 的末层快叶分割。假设在几乎每个中心 $x$，条件测度 $\mu_x^A,\mu_x^B$ 的局部维数分别是 $d_u,d_s$。

本附录说明 [Direction.exact](TheoremBBridge/CountingExact.lean) 如何从两个独立的[单向几何条件](TheoremBBridge/CountingDirection.lean)推出

$$
\lim_{\rho\downarrow0}\frac{\log\mu(B(x,\rho))}{\log\rho}
=d_u+d_s\qquad(\mu\text{-a.e. }x).
$$

于是测度的上下 Hausdorff 维数都等于 $d_u+d_s$。证明借鉴 [Barreira、Pesin 与 Schmeling 的计数方法](https://arxiv.org/abs/math/9905205)，用名字的边缘概率给计数加权。以下先给出测度论论证，再解释几何条件如何提供所需的名字。所有球均为开球。对最终为正的序列，$u_n\doteq v_n$ 表示 $n^{-1}\log(u_n/v_n)\to0$。

## 1　带权计数

取概率空间 $(X,\sigma)$、$(Y,\tau)$，可测集 $S\subset X$ 和可测关系 $y\in R_n(x)$。设 $w_n,W_n$ 为非负可测函数。若对充分大的 $n$，每当 $x\in S$ 且 $y\in R_n(x)$，都有

$$
\int_{\{z\in S\,\mid\, y\in R_n(z)\}}w_n(z)\,d\sigma(z)\le W_n(x),
$$

则对 $\sigma$ 几乎每个 $x\in S$，最终有

$$
w_n(x)\tau(R_n(x))\le (n+1)^2W_n(x).
$$

**证明。** 固定 $n,y$，记积分区域为 $D_y$，左边积分为 $J_y$。在 $D_y$ 上用 $W_n\ge J_y$，得 $\int_{D_y}w_n/W_n\,d\sigma\le1$。若 $J_y=0$，被积函数几乎处处为零。对 $y$ 积分并交换积分次序，用 Markov 不等式，例外集的测度至多为 $(n+1)^{-2}$。结论由 Borel–Cantelli 引理得到。对应 [weighted_comparison 与 ae_weighted](TheoremBBridge/CountingTransfer.lean)。

取同一有限字母表上的标签 $f_n:X\to I_n$ 和 $g_n:Y\to I_n$，令

$$
w_n(x)=\frac{\tau\{y:g_n(y)=f_n(x)\}}{\sigma\{z:f_n(z)=f_n(x)\}}.
$$

分母为零的标签可略去。**分子取参照空间的质量，分母取采样空间的质量。** 设 $x,z\in S$，并有以下两条性质。

1. 若 $\operatorname{dist}(z,x)<r_n$，则 $g_n^{-1}(f_n(z))\subset R_n(x)$。
2. 若 $R_n(x)\cap R_n(z)\ne\varnothing$，则 $\operatorname{dist}(z,x)<s_n$。

记 $K_n=(n+1)^2$。对几乎每个 $x\in S$，充分大的 $n$ 满足

$$
\frac{w_n(x)}{K_n}\,\sigma(B(x,r_n/2))
\le \tau(R_n(x)) \le K_n\,\sigma(B(x,s_n)). \tag{1}
$$

右侧用权重 $1$ 和性质 2。左侧将计数引理的参照空间换成 $(X,\sigma)$，关系换成 $y\in B(x,r_n/2)$，权重仍用上式的 $w_n$。与 $x$ 共享 $y$ 的中心 $z$ 都在 $B(x,r_n)$ 内。按 $f_n$ 的值分组，每组的权重积分至多为相应 $g_n$ 原子的 $\tau$ 质量。由性质 1，总和至多为 $\tau(R_n(x))$。特别地，式 (1) 里的球质量都用完整测度计算，无需对 $S$ 作密度估计。见 [ratio_integral、Incidence.lower 与 Incidence.upper](TheoremBBridge/CountingIncidence.lean)。

若 $w_n(x)\doteq 1$ 且 $r_n,s_n\doteq e^{-\chi n}$，$\chi>0$，则局部维数 $d$ 给出 $\tau(R_n(x))\doteq e^{-\chi dn}$。反之该速率也给出局部维数 $d$。反向推导用球质量的单调性和两个半径序列跨过任意小半径的时刻，故极限遍及所有半径。对应 `Incidence.rate` 与 `Incidence.dimension`。

## 2　两种观测与三次比较

令 $p,q$ 为两个有限可测观测。$P_n$ 读出 $p$ 在时刻 $0,\ldots,n$ 的名字，$Q_n$ 读出 $q$ 在时刻 $0,\ldots,-n$ 的名字。用 $[P_n(x)]$ 表示 $x$ 所在的名字原子。记 $\alpha$ 为 $q$ 的整个过去，$\beta$ 为 $p$ 的整个未来，均含时刻零。假设 $\alpha,\beta$ 的原子在满测度集上分别与 $A,B$ 局部相同。[局部比较](TheoremBBridge/LocalTrace.lean)将条件维数转移到 $\mu_x^\alpha,\mu_x^\beta$。

[交叉条件速率](TheoremBBridge/CrossWord.lean)给出

$$
\mu_x^\alpha[P_n(x)]\doteq\mu[P_n(x)]\doteq e^{-nh_p},\qquad
\mu_x^\beta[Q_n(x)]\doteq\mu[Q_n(x)]\doteq e^{-nh_q},
$$

其中 $h_p,h_q$ 是各自的观测熵。证明先对联合观测 $(p,q)$ 应用[条件和无条件 SMB](TheoremBBridge/WordRate.lean)。用似然估计和链式法则将等速率传给粗化的名字，再将条件缩减到另一观测的过去。由于 $\beta$ 决定 $P_n$，对 $Q_n$ 只保留 $P_n$ 作条件，仍有同一速率。由[联合质量公式](TheoremBBridge/BlockProduct.lean)，

$$
\mu([P_n(x)]\cap[Q_n(x)])\doteq e^{-n(h_p+h_q)}.
$$

取正测度可测块 $S$。令 $U_n(x)$ 为所有在 $B(x,r_n)\cap S$ 出现的 $P_n$ 原子之并，$V_n(x)$ 对 $Q_n$ 同样定义。只要求

$$
U_n(x)\cap U_n(z)\ne\varnothing,\quad
V_n(x)\cap V_n(z)\ne\varnothing
\quad\Longrightarrow\quad \operatorname{dist}(z,x)<s_n
\qquad (x,z\in S). \tag{2}
$$

两个交集的见证可以不同。$U_n,V_n$ 允许相互重叠，无需构成分割。因为每个名字出现的中心集是开球之并，相关的二元关系可测。对式 (1) 作三次应用。

1. 固定 $\alpha$ 原子，以相应条件测度采样，以 $\mu$ 为参照，两边标签均取 $P_n$，观测集取 $U_n(x)$。采样块为该原子与 $S$ 的交，但构造 $U_n(x)$ 时仍用整个 $S$。原子内 $Q_n$ 固定，故式 (2) 给出性质 2。权重是 $\mu[P_n(x)]/\mu_x^\alpha[P_n(x)]$，速率为零。解积分后得到 $\mu(U_n(x))\doteq e^{-\chi d_u n}$。
2. 交换两方向，同理得到 $\mu(V_n(x))\doteq e^{-\chi d_s n}$。
3. 以 $\mu$ 采样，以 $\mu\times\mu$ 为参照，标签分别取 $(P_n(x),Q_n(x))$ 和 $(P_n(y_1),Q_n(y_2))$，观测集为 $U_n(x)\times V_n(x)$。权重是两边缘原子质量之积除以联合原子质量，速率亦为零。参照质量恰为前两步所得质量之积，故式 (1) 的反向推导给出 $S$ 上几乎处处的维数和。

见 [Transverse.half、Transverse.joint 与 Transverse.dimension](TheoremBBridge/CountingProduct.lean)。这里的乘积只在另设的参照空间中使用，没有假设 $\mu$ 的两个名字独立。对同一观测的可数个局部块，另有 [theoremB_counting](TheoremBBridge/CountingDimension.lean) 可直接使用，各块可选不同观测。

## 3　从有限时间窗到横截性

固定一个时间方向，用 $D_i$ 表示两条轨道在时刻 $i$ 的距离。紧块上的 `TubeWindows` 条件要求两点在长度 $2k$ 的时间窗内都跟踪一条以该块为起点的参考轨道时，若 $k$ 足够大，则

$$
D_k\le e^{-ak}\max(D_0,D_{2k}), \qquad a>0.
$$

跟踪半径在第 $i$ 步为 $r e^{-ti}$。先标记对该紧块周围较窄轨道管的访问。若下一次访问还需等待 $g$ 步，就把网格直径控制在 $\varepsilon e^{-Dg}$ 以内。取足够大的 $D$、足够小的 $\varepsilon$，Lipschitz 估计保证这个精度能覆盖所需的时间窗。对中点 $i$，从 $i-(N+1)$ 之前或当时的最后一次标记开始时间窗。只需知道到 $i$ 为止的名字，就得到某个 $1\le k\le i$ 使

$$
D_i\le e^{-ak}\max(D_{i-k},D_{i+k}).
$$

这里 $N$ 为紧块条件中窗长一半的下限，选取 $k$ 的方式允许 $i+k$ 超出已知名字的末端。见 [marker_comparison](TheoremBBridge/CountingMarker.lean)。

网格虽可数，但后继数一致有界。记录局部转移编号，并加一位指示某个正概率符号是否出现。遍历性保证几乎每个点在长名字后段有此符号。由此可反推前 $\lfloor n/4\rfloor$ 步的网格值，在一个正测度子块上可统一起始时刻。对应 [finite_history](TheoremBBridge/CountingReset.lean) 和 [Direction.observation](TheoremBBridge/CountingObservation.lean)。

令 $M=\lfloor n/4\rfloor$。由 [split_decay](TheoremBBridge/CountingWindow.lean)，上述变长时间窗在 $N+1\le i<M$ 上的估计推出

$$
D_i\le C D_0 e^{-ai}+\max(1,\operatorname{diam}(X))e^{-a\max(M-i,0)}.
$$

右侧在两端分别由 Lipschitz 界和直径界控制。若有违反估计的时刻，取其中距离最大者，时间窗必给出另一个违反估计且距离严格更大的时刻，矛盾。因而任给 $\varepsilon>0$，对充分大的固定 $m$ 及随后充分大的 $n$ 有 $D_m\le\varepsilon D_0+e^{-an/8}$。

正反两个方向的正测度块未必相交。先平移一个块使其与另一块有正测度交集，有限次平移的代价可吸收到常数和稍小的指数中。再选充分大的 $m$，使交集中有正测度部分在时刻 $m$ 访问反向时间窗的紧块。缩小到一个正测度集，使所有点在固定的 $2m$ 步内足够近。以时刻 $m$ 为反向时间窗起点，得

$$
D_0\le\max(D_m,D_{-m}).
$$

见 [PrefixDecay.shift 与 Direction.midpoint](TheoremBBridge/CountingVisit.lean)。在式 (2) 中取 $r_n=e^{-\chi n}$，$\chi$ 不超过两个剩余指数。前向匹配点对给出 $D_m\le D_0/2+C_m r_n$，其中从匹配点换回球心的代价只用固定 $m$ 步的 Lipschitz 界。反向匹配点对同样控制 $D_{-m}$。于是 $D_0<(2C_m+1)r_n$，即式 (2)。见 [transverse](TheoremBBridge/CountingTransverse.lean)。

由遍历性，几乎每个点都访问所得正测度块。保持测度的双 Lipschitz 逆迭代把局部维数带回原点，这一步见 [propagate](TheoremBBridge/CountingExact.lean)。

## 4　与光滑旗标的连接

在仓库所用的紧黎曼流形、图册中导数 Hölder、无零增长率的设定下，[counting_direction](TheoremBBridge/TangentDirection.lean) 从最小正指数的切丛分解构造上述时间窗。它对新观测重建辅助圆盘分割。末层截断率为负，故紧性使该层的快叶限制自动成立，在共同满测度集上圆盘分割的末层就是观测的过去。两个满足相同指数条件的快分割局部一致，因而可把观测的过去与给定的末层标签匹配。

[UnstableFlag.direction_or_atoms](TheoremBBridge/TerminalLaw.lean) 另行处理正指数列表为空的情形。无零率时，此时测度几乎处处为原子，环境与两个条件维数均为零。对 $T,T^{-1}$ 分别应用这个判别，非原子情形由上文处理。定理 B 再分别在扩张与底空间使用这一恒等式，结合各方向的旗标维数差得到精确的增益公式。

[TheoremBExact](TheoremBExact.lean) 中的 `hyperbolic_exact_dimension` 是单个流形的入口，`theoremB_hyperbolic` 是带因子映射的入口。[因子谱比较](TheoremBBridge/Spectrum.lean) 使用光滑浸没映射的满射微分，底空间的双曲性随之得到。[TheoremBGeneral](TheoremBGeneral.lean) 还通过[允许中性方向的旗标](Neutral.zh.md)推出含零指数时的下界，这一步不使用环境维数相加。
