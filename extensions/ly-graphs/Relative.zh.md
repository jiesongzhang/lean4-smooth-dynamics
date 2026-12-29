# 附录　因子映射的双向维数增量与垂直零指数

设 $(Y,\nu,F)$ 与 $(X,\mu,T)$ 是紧黎曼流形上的微分同胚系统，$\nu$ 是遍历概率测度，$\pi:Y\to X$ 为 $C^1$ 映射且 $D\pi$ 处处满射，满足 $\pi F=T\pi$、$\pi_*\nu=\mu$。两个动力系统的正反向均为 $C^1$，正向导数满足各自的坐标 Hölder 条件。使用与 [theoremB_relative](TheoremBRelative.lean) 相同的光滑假设。记

$$
d_-(\sigma)=\inf_{\sigma(S)>0,\ S\,\mathrm{Borel}}\dim_{\mathrm H} S,\qquad
d_+(\sigma)=\inf_{\sigma(S^c)=0}\dim_{\mathrm H} S.
$$

这两种 Hausdorff 维数分别对应 `lowerHD` 和 `measureDimH`。以下用 $a,b$ 表示扩张正反两向的末层条件维数，$u,v$ 表示相应的底空间维数。谱对齐保证两向的最后指标各自对应底空间的末层。因而 [FactorFlag.dimension_identity](TheoremB.lean) 给出

$$
G_+=a-u,\qquad G_-=b-v,
$$

即两个方向的增量。设 $m_Y,m_X$ 是两系统导数零指数的重数，$m=m_Y-m_X$。下文证明的夹逼为

$$
d_-(\mu)+G_++G_-
\ \le\ d_-(\nu)
\ \le\ d_+(\nu)
\ \le\ d_-(\mu)+G_++G_-+m.
\tag{1}
$$

若零指数重数相同，式 (1) 给出精确的 Hausdorff 维数差。这里没有从 Hausdorff 维数的等式推断局部维数极限存在。

## 1　下界及上界中的两个扣除项

[theoremB_sum](TheoremBSum.lean) 给出左端的不等式。其证明在同一个计数比较中使用正向名字、反向名字和投影网格三个观测。底空间的两个条件球质量出现在权重一侧，普通球质量出现在另一侧，因而下界同时保留 $d_-(\mu)$ 和两个方向的增量。中性分支的权重方向及似然估计见 [允许零指数的旗标，第 8 节](Neutral.zh.md)。中间的不等式来自两种覆盖集定义。若扩张没有零指数，底空间也没有零指数，精确维数公式已给出 (1)。以下处理扩张有零指数的分支。

上界的证明同时利用两个事实。

- 在局部坐标中，给定投影和两个时间端点之后，只需另记 $m$ 个实坐标。这使连续坐标的体积因子从 $r^{m_Y}$ 变为 $r^m$。
- 把底空间的两个名字也放进扩张的观测中。参照空间内所有可用样本的总质量受底空间可见名字的质量乘积控制。这在计数时扣除 $u+v$，使 $a+b$ 变为 $G_++G_-$。

## 2　只记录垂直的中性方向

### 2.1　从切向分解得到有限时间不等式

记 $W_z$ 为 $F$ 在 $z$ 的零指数空间。两向增长率检验识别出这个空间，因子导数将它映满 $T$ 在 $\pi z$ 的零指数空间。[CenterRank.factor_exact](TheoremBBridge/SpectrumExcessRank.lean) 因而给出几乎处处的恒等式

$$
m_Y=m_X+\dim(W_z\cap\ker D\pi_z).
$$

选线性映射 $p_z:T_zY\to\mathbb R^m$，使其在上式的交空间上为同构。$Z=(p_z,D\pi_z)$ 在 $W_z$ 上单射，故有线性映射 $R$ 使 $RZ$ 在 $W_z$ 上为恒等。对任意 $w\in W_z$ 写出 $v=RZv+(I-RZ)(v-w)$，得到

$$
\|v\|\le C_z\bigl(\|p_zv\|+\|D\pi_zv\|+\|v-w\|\bigr).
\tag{2}
$$

见 [Excess.detect](TheoremBBridge/SpectrumExcessAlgebra.lean)。

现在取 $w$ 为 $v$ 沿正、负、零三种指数带分解的零分量。对正分量，在 $F^\ell z$ 处先用分裂投影的范数界控制其像，再用正指数带上的反向导数估回 $z$。负分量则在 $F^{-\ell}z$ 处用正向导数估回。下列两点保证可以同时对所有 $v$ 作此估计。

1. 在固定端点，取可测正交标架。对正带的反向导数、负带的正向导数，各标架向量的增长率都严格为负。取小于非零谱隙的正数，用有限维范数估计吸收标架向量个数及端点的分裂投影范数。于是有可测检验 $P_\ell$，几乎每个端点对充分大 $\ell$ 通过检验。见 [band_test](TheoremBBridge/SpectrumExcessBand.lean) 和 [component](TheoremBBridge/SpectrumExcessOrbit.lean)。
2. 检验失败的集合 $A_\ell$ 满足 $\nu(A_\ell)\to0$。任一端点失败的初值集测度至多 $2\nu(A_\ell)$。对每个 $N$，所有 $\ell\ge N$ 都至少有一个端点失败的初值集因此为零测集。可数并后，几乎处处存在任意大的共同成功时间。见 [endpoints](TheoremBBridge/SpectrumExcessMeasure.lean)。

这给出 $\|v-w\|$ 关于两端点导数范数最大值的指数衰减估计，见 [midpoint](TheoremBBridge/SpectrumExcessMidpoint.lean) 和 [tangent_midpoint](TheoremBBridge/SpectrumExcessTangent.lean)。代入 (2)，减小指数以吸收乘法常数。[excess_bound](TheoremBBridge/SpectrumExcess.lean) 的结论是存在 $\lambda>0$，对任意正测度 Borel 集，都可在任意大的 $\ell$ 处找到其中一点 $z$，使所有 $v\in T_zY$ 满足

$$
\|v\|\le C_z(\|p_zv\|+\|D\pi_zv\|)
 +e^{-\lambda\ell}\max\{\|D(F^\ell)_zv\|,\|D(F^{-\ell})_zv\|\}.
\tag{3}
$$

### 2.2　从导数到局部距离

采用有限组有统一距离界和切向标架界的坐标图。固定 $z$ 及其所选坐标图 $\varphi$，把坐标差 $\varphi(x)-\varphi(z)$ 用中心标架送入 $T_zY$，记作 $v_z(x)$。局部有 $d(x,y)\le D\|v_z(x)-v_z(y)\|$。对 $g=\pi,F^\ell,F^{-\ell}$ 分别在点 $z,gz$ 固定所选图，坐标表示的严格可微性给出

$$
\|Dg_z(v_z(x)-v_z(y))\|
 \le B_g\,d(gx,gy)+\varepsilon d(x,y).
$$

$\varepsilon>0$ 任取，邻域可依赖于 $\ell,z,\varepsilon$，但两端点映射的 $B_g$ 可取统一常数。见 [strict_chart_matrix](TheoremBBridge/AmbientRelativeFrame.lean) 和 [frame_image](TheoremBBridge/AmbientRelativeChord.lean)。

取 $f=p_z\circ v_z$。在 (3) 中令 $v=v_z(x)-v_z(y)$，固定 $\ell,z$ 后取 $\varepsilon$ 足够小，将所有 $d(x,y)$ 误差吸收到左侧。再减小指数以吸收统一的端点系数，得到某个 $\gamma>0$ 及邻域内的不等式

$$
d(x,y)\le C\bigl(\|f(x)-f(y)\|+d(\pi x,\pi y)\bigr)
+e^{-\gamma\ell}\max_{\pm}d(F^{\pm\ell}x,F^{\pm\ell}y).
\tag{4}
$$

这里 $C$ 可依赖于 $\ell,z$。缩小邻域使 $\|f\|\le4$，在邻域外延为零。取 $z$ 时先将给定正测度集与其限制测度的支撑相交，就能保证这个邻域与原集仍有正测度交。见 [frame_compare](TheoremBBridge/AmbientRelativeCompare.lean) 和 [relative_patch](TheoremBBridge/AmbientRelativeGeometry.lean)。

## 3　共同的正测度块

取 $d_0>d_-(\mu)$，再取正测度 Borel 集 $E\subset X$ 使 $\dim_{\mathrm H}E<d_0$。以下名字都是有限观测在第 $0,\dots,n$ 个时刻的取值，正、反向分开选择观测。对于名字 $P_n$，记

$$
\mathcal U(D,P_n,r,x)
=\{y:\exists z\in D\cap B(x,r),\ P_n(y)=P_n(z)\}.
$$

### 3.1　底空间的两个名字

在 $E$ 中取正测度子集 $D$ 及底空间正、反向名字 $p_n,q_n$。对充分小的固定 $\chi>0$，记 $r_n=e^{-\chi n}$。任取 $g>-\chi(u+v)$，几乎每个 $x\in D$ 对充分大的 $n$ 满足

$$
\mu(\mathcal U(D,p_n,r_n,x))\,
\mu(\mathcal U(D,q_n,r_n,x))\le e^{gn}.
\tag{5}
$$

这里可以先选 $D,p,q$，再选 $\chi$。当底空间熵为零时，$u=v=0$，可取平凡观测。其余情形依次用正、反向的局部叶相交估计，再代入叶上条件维数。见 [BaseSeen](TheoremBBridge/AmbientRelativeBase.lean)、[UnstableFlag.seen](TheoremBBridge/BaseSeen.lean) 和 [TangentComparison.base_seen](TheoremBBridge/FactorSeen.lean)。

### 3.2　扩张的两个名字

在 $\pi^{-1}D$ 上，对正、反向各使用一次 [WordGrowth](TheoremBBridge/AmbientTests.lean)，增长指数取 $\gamma/2$。在共同正测度集上得到两个扩张观测 $P,Q$。若两点共享相应方向的名字，则对固定的 $\ell$ 和充分大的 $n$，有

$$
d(F^{\pm\ell}x,F^{\pm\ell}y)
 \le c e^{\gamma\ell/2}d(x,y)+e^{-sn},
$$

其中 $s>0$ 取两个方向允许的较小值。选择满足 (5) 的 $\chi\le s$。在 (4) 可用的时间中选取足够大的 $\ell$，使 $c e^{-\gamma\ell/2}\le 1/2$，并将集合缩到 (4) 的邻域上，得到正测度块 $S_0$。

设 $x,y\in S_0$。若两个方向各有一对在 $S_0$ 中的见证点，分别距 $x,y$ 小于 $r_n$，且这一对的对应名字相同，那么用 $F^{\pm\ell}$ 的 Lipschitz 界将端点估计从见证点移回 $x,y$，可得

$$
\max_{\pm}d(F^{\pm\ell}x,F^{\pm\ell}y)
 \le c e^{\gamma\ell/2}d(x,y)+C_\ell r_n.
$$

两对见证点可以不同。若还有 $\|f(x)-f(y)\|<2r_n$ 和 $d(\pi x,\pi y)<2r_n$，代入 (4) 并吸收右侧至多一半的 $d(x,y)$，得到 $d(x,y)<C' r_n$。见 [RelativePatch.test](TheoremBBridge/AmbientRelativePatch.lean)。这个蕴含在缩小 $S_0$ 后仍成立。

### 3.3　使底空间估计一致

固定 $g$。令 $D_j\subset D$ 为 (5) 对所有 $n\ge j$ 成立的点集。选取某个 $j$，使 $S=S_0\cap\pi^{-1}D_j$ 有正测度。于是对每个 $n\ge j$ 和**所有** $x\in X$ 都有

$$
\mu(\mathcal U(D_j,p_n,r_n/2,x))\,
\mu(\mathcal U(D_j,q_n,r_n/2,x))\le e^{gn}.
\tag{6}
$$

若 $D_j$ 与 $B(x,r_n/2)$ 相交，取其中一点 $z$，则此球包含在 $B(z,r_n)$ 内，对 $z$ 用 (5) 即可。若不相交，左端为零。见 [uniform_seen](TheoremBBridge/AmbientRelativeEnvelope.lean)。

## 4　用参照空间内的可用质量改进计数

### 4.1　同时观察投影与扩张

正、反向分别换用扩张观测

$$
P'=(P,p\circ\pi),\qquad Q'=(Q,q\circ\pi).
$$

固定 $\psi>\chi$，设 $t_n=e^{-\psi n}$。在 $y\in S$ 处置

$$
A_n(y)=\mathcal U(S,P'_n,t_n,y),\qquad
B_n(y)=\mathcal U(S,Q'_n,t_n,y).
$$

在 $X\times Y\times Y\times\mathbb R^m$ 上取独立样本，参照概率为 $\tau=\mu\otimes\nu\otimes\nu\otimes\rho$。$\rho$ 是原点半径 $6$ 的球上归一化体积，对 $\|w\|\le4$ 和 $0<r\le1$ 有 $\rho(B(w,r))=c_mr^m$，包括 $m=0$ 的情形。定义关系

$$
R_n(y)=B(\pi y,r_n/4)\times A_n(y)\times B_n(y)\times B(f(y),r_n).
$$

若 $R_n(y)$ 与 $R_n(z)$ 相交，前后两个扩张名字分别提供所需的见证点对。首末坐标提供投影和中性坐标距离界。由第 3.2 节知 $d(y,z)<C'r_n$。

### 4.2　共同支撑

若 $(x,y_1,y_2,w)\in R_n(y)$，由 $y_1\in A_n(y)$ 可取 $z\in S\cap B(y,t_n)$，使得 $P'_n(y_1)=P'_n(z)$。因 $\pi F=T\pi$，投影后有 $p_n(\pi y_1)=p_n(\pi z)$。记 $L$ 为 $\pi$ 的 Lipschitz 常数。充分大时 $Lt_n\le r_n/4$，故

$$
d(\pi z,x)\le L t_n+d(\pi y,x)<r_n/2.
$$

反向同理。因此对全部 $y\in S$，$R_n(y)$ 均包含在同一可测集

$$
H_n=\{(x,y_1,y_2,w):
 \pi y_1\in\mathcal U(D_j,p_n,r_n/2,x),\
 \pi y_2\in\mathcal U(D_j,q_n,r_n/2,x)\}
$$

内。由 $\pi_*\nu=\mu$、独立乘积及 (6)，对 $x$ 积分就得到 $\tau(H_n)\le e^{gn}$。见 [projected_seen](TheoremBBridge/AmbientRelativeTest.lean) 与 [envelope_mass](TheoremBBridge/AmbientRelativeEnvelope.lean)。这个计算只在参照概率中使用独立性，没有将同一轨道的两个名字视为独立。

### 4.3　比较不等式

对每个 $n$，先将 $\tau$ 限制在 $H_n$ 上并归一化。固定样本能匹配到的所有中心都在任一这样的中心的 $C'r_n$ 球内。由 [weighted_comparison](TheoremBBridge/CountingTransfer.lean)，相对于归一化参照概率，超过 $(n+1)^2\nu(B(y,C'r_n))$ 的中心在 $S$ 中的测度至多 $(n+1)^{-2}$。若 $\tau(H_n)=0$ 则所需不等式自动成立。乘回 $\tau(H_n)$，应用 Borel–Cantelli，得到几乎每个 $y\in S$ 对充分大 $n$ 都满足

$$
\mu(B(\pi y,r_n/4))\,
\nu(A_n(y))\,\nu(B_n(y))\,c_m r_n^m
\le (n+1)^2\,\nu(B(y,C'r_n))\,e^{gn}.
\tag{7}
$$

这一步对应 [small_support](TheoremBBridge/AmbientRelativeTransfer.lean) 和 [RelativeTest.volume](TheoremBBridge/AmbientRelativeVolume.lean)。$e^{gn}$ 在右侧，移到左侧后将提供底空间两个末层维数的扣除。

## 5　由 (7) 得到 Hausdorff 维数上界

### 5.1　扩张名字的质量下界

[TerminalCost.seen](TheoremBBridge/AmbientSeen.lean) 适用于任意固定有限观测，包括 $P',Q'$。对于 $\alpha<-\psi a,\ \beta<-\psi b$，在 $S$ 上几乎处处，充分大 $n$ 有

$$
\nu(A_n(y))\ge e^{\alpha n},\qquad
\nu(B_n(y))\ge e^{\beta n}.
$$

[FactorSeen](TheoremBBridge/FactorSeen.lean) 的 `up_cost` 将这个估计用于给定两组旗标的末层。证明使用达到 KS 熵的一步细化符号，见 [允许零指数的旗标，第 6.1 节](Neutral.zh.md)。

### 5.2　底空间普通球的质量

由 $\dim_{\mathrm H}D_j\le\dim_{\mathrm H}E<d_0$ 得到对几乎每个 $x\in D_j$，有无穷多个 $n$ 使

$$
\mu(B(x,r_n/4))\ge e^{-\chi d_0 n}.
$$

否则，失败点中会有正测度集合，其普通球质量最终一直有指数上界 $-\chi d_0$。由质量分布原理，此集的 Hausdorff 维数至少为 $d_0$，矛盾。使用半径 $r_n/2$ 的已有估计时只需将下标平移固定步数。通过 $\pi_*\nu=\mu$，这一无穷多次成立的性质可用于 $S$ 中几乎每个中心的投影。

### 5.3　指数与极限的次序

固定

$$
d_1>d_0+(a-u)+(b-v)+m.
$$

先取 $g>-\chi(u+v)$ 充分接近其下限，再取 $\psi>\chi$ 充分接近 $\chi$，以及 $\alpha,\beta$ 充分接近各自上限，使

$$
-\chi d_1<-\chi d_0+\alpha+\beta-\chi m-g.
$$

固定系数 $c_m$ 和多项式损失都能由严格余量吸收。结合 (7)，几乎每个 $y\in S$ 有无穷多个 $n$ 使

$$
\nu(B(y,C'r_n))\ge e^{-\chi d_1 n}.
$$

由遍历性，几乎每个点的某次正向迭代落入 $S$ 中上述性质成立的部分。用逆迭代的 Lipschitz 常数将球拉回，半径前允许有依赖于该点的常数。对任意 $d_2>d_1$ 用指数余量吸收这一常数，得到满测度集上每一点都有任意小的半径 $r$ 使闭球质量至少为 $r^{d_2}$。细覆盖原理给出 $d_+(\nu)\le d_2$。

依次让 $d_2,d_1,d_0$ 趋向各自下限，得到 (1) 的右端不等式。上述步骤分别见 [RelativeTest.mass](TheoremBBridge/AmbientRelativeMass.lean)、[frequent_base、spread_frequent 与 measureDimH_le_frequent](TheoremBBridge/AmbientRelativeFrequent.lean)、[relative_upper](TheoremBBridge/AmbientRelativeUpper.lean) 和 [TangentComparison.upper_patch](TheoremBBridge/FactorUpper.lean)。

在本节的遍历设定下，任意正测度 Borel 集的逆迭代并有满测度，各次逆迭代都不增加 Hausdorff 维数。所以两个系统分别都有 $d_+=d_-$，见 [ergodic_dimension](TheoremBBridge/ErgodicDimension.lean)。特别地，$m=0$ 时由 (1) 得

$$
d_+(\nu)-d_+(\mu)=G_++G_-.
$$

## 6　保留普通球质量的局部版本

上述计数还允许保留底空间的普通球质量，直接比较两空间的小球。下面两个估计分别说明其适用的条件。两式中的常数可以不同，也可依赖于点及所选指数。

### 6.1　扩张球质量的下界

保留第 3 至第 4 节的假设，取 $E=X$，不再要求 $\dim_{\mathrm H}E<d_0$。令 $G=G_++G_-$。对 $e>G+m$ 选 $G+m<d<e$。由 (7) 和扩张名字的质量下界，选择参数使 $-\chi d<\alpha+\beta-\chi m-g$，得到几乎每个 $y\in S$ 对充分大的 $n$ 满足

$$
\mu(B(\pi y,r_n/4))\,r_n^d\le \nu(B(y,C'r_n)).
$$

这一步没有使用无穷多个尺度上的底空间质量估计。见 [RelativeTest.mass_lower](TheoremBBridge/RelativeLocalMass.lean)。

取几乎任一点的一次正向访问，靠 $T$ 的正向 Lipschitz 界缩小左边球，用 $F^{-1}$ 的 Lipschitz 界放大右边球。保测性和半共轭使该估计变为 $\mu(B(\pi y,s_y r_n))r_n^d\le \nu(B(y,c_y r_n))$。选取相邻两项使 $c_y r_{n+1}\le r<c_y r_n$，并取 $K=s_y/(c_y e^\chi)$，则 $Kr\le s_y r_{n+1}$。由于 $r/r_{n+1}$ 有正的上下界且 $e>d$，对充分小的 $r$ 有 $r^e\le r_{n+1}^d$。所以

$$
\mu(B(\pi y,Kr))\,r^e\le \nu(B(y,r)).
$$

见 [spread_relative](TheoremBBridge/RelativeLocalSpread.lean)、[relative_lower_radii](TheoremBBridge/RelativeLocalInterpolate.lean) 和 [relative_mass_lower](TheoremBBridge/RelativeLocalUpper.lean)。

### 6.2　扩张球质量的上界

改用 [第 8 节的三项质量比](Neutral.zh.md)，这里需要两向的投影条件质量比较及底空间的网格。固定 $e<d<c<G$。对任意正测度 Borel 集，在其中的一个正测度块上保留底空间球质量，可得几乎每个 $y$ 对充分大的 $n$ 满足

$$
\nu(B(y,r_n/2))\le \mu(B(\pi y,K_0r_n))\,r_n^c.
$$

见 [mass_upper_overlap](TheoremBBridge/RelativeLocalOverlap.lean)。用相邻两项夹住 $r$，这次在右侧选放大的底空间球，取稍小的指数 $d$，得到充分小 $r$ 上的连续半径估计。

要从各块推到几乎处处，先在固定半径列 $e^{-n}$ 上检查估计，并将投影球的放大倍数取为正整数。满足某个整数倍数且从某个下标起估计一直成立的点集是 Borel 集。若补集有正测度，可在其中再取一个上述正测度块，块上几乎每点都满足某个整数倍数的估计，矛盾。最后用 $e<d$ 再作一次半径插值，得到几乎处处存在 $K>0$，对充分小 $r$ 有

$$
\nu(B(y,r))\le \mu(B(\pi y,Kr))\,r^e.
$$

见 [relative_upper_radii](TheoremBBridge/RelativeLocalRadii.lean)、[relative_upper_cover](TheoremBBridge/RelativeLocalCover.lean) 和 [relative_mass_upper](TheoremBBridge/RelativeLocalLower.lean)。
