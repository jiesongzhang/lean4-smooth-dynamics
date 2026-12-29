# 附录　允许零指数的 Ledrappier–Young 旗标

设 $T$ 是紧黎曼流形上的 $C^1$ 微分同胚，正向导数满足图册中的 Hölder 估计，$\mu$ 是遍历不变概率。切丛的不同 Lyapunov 指数按严格降序排列，其中正指数为 $\lambda_1>\cdots>\lambda_q>0$，相应重数为 $m_i$。允许任意重数的零指数。

[ledrappier_young_general](TheoremBBridge/NeutralFlag.lean) 构造一列递增分割 $L_i$，使第 $i$ 层条件测度的局部维数几乎处处等于常数 $\delta_i$。从第零层的 $\delta_0=h_0=0$ 出发，有

$$
0\le \delta_i-\delta_{i-1}\le m_i,\qquad
h_i-h_{i-1}=\lambda_i(\delta_i-\delta_{i-1}),\qquad
h_q=h_\mu(T).
$$

这里 $h_i$ 是分割的单步条件熵。每个正层的原子在共同满测度集上局部对应双 Lipschitz 圆盘。通过同一快分割检验的其他分割，其条件测度有相同的局部维数。对逆映射应用这一结论，得到同一文件中的 `ledrappier_young_two_sided_general`。两向旗标的末层熵相同。

证明沿用 `LedrappierYoung` 库的切丛分解、移动坐标、分割塔和熵增量公式。熵为零时用单点分割的已有构造，无零指数时用已有的双曲旗标。以下讨论剩下的情形。正熵保证有正、负指数，此时还存在零指数。

## 1　正截止与两种过去

记 $T^{-j}$ 为第 $j$ 次逆迭代，$D_j(x,y)=\operatorname{dist}(T^{-j}x,T^{-j}y)$。用 $W_\tau(x)$ 表示满足下述条件的点 $y$ 的集合。存在 $v>\tau$ 和有限常数 $C$，使得最终有 $D_j(x,y)\le C e^{-vj}$。设 $w$ 为可测观测，$P_w(x)=(w(T^{-j}x))_{j\ge0}$ 为其完整过去。

[NeutralCuts](TheoremBBridge/NeutralCuts.lean) 选取正层截止，使 $\tau_i$ 严格介于 $\lambda_i$ 和下一指数之间。特别地，$0<\tau_q<\lambda_q$。第 $i$ 层的等价关系是

$$
P_w(x)=P_w(y),\qquad y\in W_{\tau_i}(x).
$$

所有正层共用一个固定的 $w$。末层关系仍含快叶限制，单凭 $P_w(x)=P_w(y)$ 一般不能推出指数收缩。另有一族辅助观测 $w_p$，随正参数 $p$ 改变，仅在第 4 节恢复熵时使用。

## 2　沿标记时刻反向归纳

令 $\tau=\tau_q$，取 $\tau<a<\lambda_q$。选 $0<\beta<\lambda_q$ 为快叶内部的边界避让速率，再选 $0<t<\min(\tau,\beta,a/2)$。[leaf_tube](TheoremBBridge/NeutralBlock.lean) 给出正测度紧块 $K$、半径 $r>0$ 及常数 $C>0$。若 $z\in K$，两点 $x,y$ 在每个逆迭代时刻 $j$ 同时满足

$$
D_j(z,x),D_j(z,y)\le r e^{-tj},\qquad y\in W_\tau(x),
$$

则 $D_j(x,y)\le C e^{-aj}$ 对一切 $j\ge0$ 成立。证明在以 $z$ 为基点的同一组移动坐标内比较两条轨道。快叶条件排除慢锥，初始坐标均有界。对可测的图半径和失真常数同时作紧块截取，即得一致估计。

取正测度标记集 $G$，其中每个点都跟踪某个 $z\in K$，误差至多为 $(r/2)e^{-tj}$。用库中的 `marker_tube` 和 `marker_grid` 选取 $w$，使后继符号的数目一致有界，且具有速率 $\beta$ 的边界避让性质。具体地，几乎每个 $x$ 都有 $\eta_x>0$，若 $D_j(x,y)\le\eta_x e^{-\beta j}$ 对所有 $j$ 成立，则两点的完整过去相同。网格还有一条间隙估计。若从时刻 $m$ 开始连续 $g$ 步未访问 $G$，同名点对满足

$$
D_m(x,y)\le\varepsilon e^{-Dg}.
$$

取整数 $N$ 足够大，使 $C e^{-ai/2}\le(r/2)e^{-ti}$ 对 $i\ge N$ 成立。逆映射的 Lipschitz 常数记为 $L$。取 $D$ 足够大、$0<\varepsilon\le r/2$ 足够小，使

$$
L^{i-1}\varepsilon e^{-Dg}\le(r/2)e^{-ti}
\quad\text{在 }1\le i\le 2(N+1+g)\text{ 时成立。}
$$

对同过去的快叶点对，记时刻 $m$ 为一次访问，意即 $T^{-m}x\in G$。证明每次访问都满足强估计 $D_{m+i}(x,y)\le C e^{-ai}$。只需先证明该次访问的弱估计 $D_{m+i}(x,y)\le(r/2)e^{-ti}$ 对全部 $i$ 成立，再通过三角不等式和上述紧块估计升级。

由于两点属于同一快叶，且 $t<\tau$，充分晚的每次访问都满足弱估计。假设比 $m$ 晚的所有访问已满足强估计。设下一次访问是 $m+1+g$。在 $i=0$ 用固定网格，在 $1\le i\le2(N+1+g)$ 用从 $m+1$ 开始的间隙估计及 Lipschitz 界。对更大的 $i$，归纳假设给出

$$
D_{m+i}(x,y)\le C e^{-a(i-1-g)}\le C e^{-ai/2}\le (r/2)e^{-ti}.
$$

若无后继访问，每个有限长度的间隙估计都可使用。由此完成向前面访问时刻的归纳。详见 [marker_leaf 与 leaf_observation](TheoremBBridge/NeutralMarker.lean)。起始时刻未落在 $G$ 时，以首次访问引入可测前因子，得到对几乎每个中心成立的强估计。

## 3　固定观测上的正层旗标

前一步的估计先给出末层关系的可测编码。具体做法是用紧集覆盖，在各紧集内记录与中心同过去且满足强估计的所有点。由于 $a>\tau$，所得集合恰为末层等价类在该紧集上的截面。用可数基编码这些截面，并在满测度集上选择一个共同代表。

每层每组精度的局部坐标半径可以不同。若半径沿轨道每步的对数变化至多为 $\zeta<a$，则从某个依代表可测决定的时刻起，整个类都进入该代表的移动坐标。把那里的横向坐标拉回，所得不等式仍保留指数，只改变前因子。[DelayedFlag.on_leaf](TheoremBBridge/NeutralDelay.lean) 利用正层关系都细于末层关系这一点，同时处理全部正层。用有理内界令同一满测度集适用于连续变化的精度。

[neutral_disk_flag](TheoremBBridge/NeutralDisks.lean) 用这些估计构造分割塔。固定观测的边界避让性质提供圆盘在原子中的局部包含关系，快叶收缩和圆盘捕获估计给出反向包含。还需论证末层有全熵。

## 4　中性带与熵端点

设零指数重数为 $m$。固定 $\tau_q<f<\lambda_q$。对每个 $p>0$，选足够小的 $\epsilon>0$，使 $3\epsilon<p$ 且 $2\epsilon<f$，同时让 $-\epsilon$ 高于所有负指数。可在零指数处取一组宽为 $2\epsilon$ 的坐标估计。[neutral_refinements](TheoremBBridge/NeutralControl.lean) 选可数网格 $w_p$，网格直径小于这次的移动坐标半径，后继数一致有界。

令 $P$ 为 $(w,w_p)$ 的完整过去。在同一 $P$ 原子内取横向坐标 $\pi\in\mathbb R^m$。在满测度集上，记 $d_\pi(x,y)=\|\pi(x)-\pi(y)\|$，则

$$
D_n(x,y)\le C(x)\big(e^{\epsilon n}d_\pi(x,y)+e^{-fn}\big),\qquad
d_\pi(x,y)\le C(x)e^{\epsilon n}\big(D_n(x,y)+e^{-fn}\big).
$$

若 $\pi(x)=\pi(y)$，首式和 $f>\tau_q$ 保证这两点同属末层快叶，且 $P$ 已给出相同的固定过去，故末层标签相同。

取任意接近满测度的集合使 $C(x)\le C$。若 $0\le j<n$，两条轨道在初始和第 $j$ 步都落在这个集合内，第 $j$ 步有共同过去 $P$，初始横向距离至多 $e^{-pn}$，则在初始时刻也有共同过去。将首式用于初始点，次式用于第 $j$ 步的点并回退 $j+n$ 步，得到

$$
d_\pi(T^jx,T^jy)
\le C(C+1)\big(e^{(3\epsilon-p)n}+e^{(2\epsilon-f)n}\big)\longrightarrow0.
$$

这正是中性坐标的有限窗口跟踪条件。联合观测后继数仍一致有界，遍历性允许用有限观测恢复其完整过去。应用库中的窗口熵估计，得到 $h_\mu(T)\le h_q+pm$。固定的末层标签及 $m$ 均与 $p$ 无关。令 $p\downarrow0$，结合一般的条件熵上界即得 $h_q=h_\mu(T)$。见 [NeutralRefinements.endpoint](TheoremBBridge/NeutralEntropy.lean)。

最后由 [NeutralDiskFormula](TheoremBBridge/NeutralFormula.lean) 汇总各正层的维数、熵和重数界，再转回切丛得到旗标。上述公式描述条件测度。零指数方向可能携带额外的环境维数，因而不能仅凭两套旗标断言环境维数等于两个末层维数之和。

## 5　环境测度的下界

设两向末层条件维数为 $d_u,d_s$，流形维数为 $d$。[general_lower_dimension](TheoremBBridge/AmbientLower.lean) 给出

$$
d_u+d_s\le \underline{\dim}_{\mathrm H}\mu\le d,
\qquad
\underline{\dim}_{\mathrm H}\mu
=\inf_{\mu(E)>0}\dim_{\mathrm H} E.
$$

右边的上界来自[有限双 Lipschitz 图册](TheoremBBridge/AmbientBound.lean)。若熵为零，各个非负熵增量均为零，所有正层维数也都为零。以下设熵为正。左边的下界只用[带权计数附录](Counting.zh.md)中三个比较各自的一个方向，因而几何要求也相应减弱。

### 5.1　单个原子上的局部估计

记 $A$ 为正向旗标的末层标签。存在 $a>0$ 和可测前因子 $C$。固定 $m$ 后，对几乎每个中心 $x$，存在邻域 $U_x$，使 $A$ 的同一原子内、同属 $U_x$ 的正则点 $y,z$ 满足

$$
\operatorname{dist}(z,y)\le C(T^m x)e^{-am}\operatorname{dist}(T^m z,T^m y).
$$

这里的原子是 $x$ 所在的原子。证明用最小正指数的移动坐标，把比较弦两端都放在以 $T^m x$ 为参考的坐标中。先由原子上的一致逆向收缩，在足够小的邻域内得到任意小的、略慢速率的跟踪误差。固定的 $T^m$ 只给误差乘上 Lipschitz 常数。初始弦在坐标中的长度再用图的 Lipschitz 估计控制，故保留了右端的实际弦长。见 [LeafLipschitz.expands](TheoremBBridge/AmbientPlaque.lean)。

另一方面，任取 $0<b<a$ 及正测度可测集。在其中一个正测度子块上可以选有限正向观测 $p$ 与常数 $K,s>0$。每个固定的 $m$ 对应充分大的 $n$，只要 $u$ 在子块内，且 $u,v$ 在 $0,\ldots,n$ 的 $p$ 名字相同，就有

$$
\operatorname{dist}(T^m u,T^m v)
\le K e^{bm}\operatorname{dist}(u,v)+e^{-sn}.
$$

为此对逆系统选最后一个非负指数为中间带。可数网格保证同名点留在图域内。在移动坐标中，若一步弦长超过 $e^\gamma$ 倍的前一步弦长，则慢分量占优，下一步必至少再扩张 $e^\sigma$ 倍，其中 $0<\gamma<\sigma$。这个条件会持续到窗口末端。末端的坐标弦长有界，故第 $m$ 步弦长至多为 $e^{\gamma m}$ 倍的初始弦长加上常数倍的 $e^{-\sigma(n-m)}$。选择 $\gamma$ 和图失真足够小，转换回原距离，再用有限观测恢复可数网格的一段前缀，即得上式。见 [neutral_segment](TheoremBBridge/AmbientWindow.lean)、[neutral_word_growth](TheoremBBridge/AmbientGrowth.lean) 与 [GridGrowth.word](TheoremBBridge/AmbientTests.lean)。

### 5.2　从局部相交到维数和

取一个 $C$ 一致有界的正测度块，记上界为 $J$。由遍历性，在原来的正测度子块上可取充分大的固定 $m$，使其中正测度部分在时刻 $m$ 进入该块，并使 $JK e^{(b-a)m}\le1/2$。在这部分上取 $r_n=e^{-\chi n}$，其中 $0<\chi\le s$。若上一节的 $y,z$ 各有距离小于 $r_n$ 的见证 $u,v$，而这两个见证有相同的正向名字，则两式及 $T^m$ 的 Lipschitz 界给出

$$
\operatorname{dist}(z,y)\le \tfrac12\operatorname{dist}(z,y)+C_m r_n.
$$

见证可以在原子之外。反方向再作一次相同选取，并把 $\chi$ 取为两向上限的较小者。所得正测度子块记为 $S$。见 [PlaqueExpansion.overlap](TheoremBBridge/AmbientCombine.lean)。

令 $U_n(x)$ 为 $S\cap B(x,r_n)$ 内出现的全部正向名字原子之并，$V_n(x)$ 为反向的对应集合。在 $A$ 的每个典型原子内，按上述邻域取可数基细分，对每块单独用计数比较的上界。解积分得到几乎每个 $x\in S$ 最终满足

$$
\mu(U_n(x))\le(n+1)^2\mu_x^A(B(x,C' r_n)).
$$

反向同理。这里只要局部相交控制，见 [LeafOverlap.upper](TheoremBBridge/AmbientOverlap.lean)。联合比较只用覆盖关系，以两个边缘质量之积除以联合质量为权重 $w_n(x)$。由交叉条件速率，$n^{-1}\log w_n(x)\to0$。于是

$$
w_n(x)\mu(B(x,r_n/2))\le(n+1)^2\mu(U_n(x))\mu(V_n(x)).
$$

综合两式给出球质量的指数上界 $-\chi(d_u+d_s)$。对任何小于 $d_u+d_s$ 的正指数，用相邻两个离散半径夹住任意小半径，再取正测度部分统一起始尺度，应用质量分布原理。[le_dimH_of_overlap](TheoremBBridge/AmbientComparison.lean) 和 [le_dimH_of_upper_rate](TheoremBBridge/AmbientMass.lean) 因而给出 $\dim_{\mathrm H}S\ge d_u+d_s$。最初的正测度集可以任取，这就证明了下界。该结论对单个测度成立，不能将两个这样的下界相减得到因子映射的维数差。

## 6　由中性秩控制环境测度的上界

令 $m$ 是使正、反两个导数增长率同时为零的纯指数子空间的维数，缺少零指数时取 $m=0$。[CenterRank](TheoremBBridge/AmbientRank.lean) 用双向增长检验定义此数，`CenterRank.on_spectrum` 证明它几乎处处等于给定切丛分解中零指数的重数。[general_ambient_dimension](TheoremBBridge/AmbientUpper.lean) 给出

$$
d_u+d_s\le\underline{\dim}_{\mathrm H}\mu
\le\overline{\dim}_{\mathrm H}\mu
\le d_u+d_s+m,\qquad
\overline{\dim}_{\mathrm H}\mu=\inf_{\mu(E^c)=0}\dim_{\mathrm H}E.
$$

结论也适用于任给的两向切丛旗标，见同一文件的 `UnstableFlag.center_bounds`。无零指数时直接用[双曲情形的局部维数等式](TheoremBExact.lean)。以下设有零指数，重点证明最右边的不等式。

### 6.1　给定末层标签的任意有限名字

重新构造第 3 节的末层标签 $A$，使它具有一个有限单步细化符号 $p_0$。也就是说，$A\circ T$ 与 $(A,p_0)$ 定义相同分割。固定观测 $w$ 虽然只有可数个值，但其后继数一致有界，因而存在这样的有限符号。给定旗标的内在维数性质保证新标签仍有条件维数 $d_u$。由第 4 节，单步信息的均值就是 $h=h_\mu(T)$。若正层为空，取单点标签和常数符号，$h=d_u=0$。见 [terminal_cost](TheoremBBridge/AmbientCost.lean)。

对任意有限可测观测 $p$，记 $P_n$ 为时刻 $0,\ldots,n$ 的名字，$R_n$ 为观测 $(p,p_0)$ 在相同时段的名字，$F_n$ 只读 $p_0$ 的 $0,\ldots,n-1$。由单步细化，
$n^{-1}\log \mu_x^A(F_n(x))\to-h$。普通名字的速率为 $n^{-1}\log\mu(R_n(x))\to-h_R$，其中 $h_R\le h$。对典型中心最终有

$$
(n+1)^{-2}\mu(R_n(x))\le\mu_x^A(R_n(x))\le\mu_x^A(F_n(x)).
$$

左边用似然比较，右边用名字的包含关系。于是 $h_R=h$，且给定 $A$ 前后 $R_n$ 质量速率相同。[refined_rate](TheoremBBridge/AmbientTerminal.lean) 再用 [condition](TheoremBBridge/CrossWord.lean) 把速率相等传给较粗的 $P_n$。这一步不要求 $p$ 生成，也不要求 $p$ 由叶标签决定。

在一个固定可测块 $S$ 上取 $r_n=e^{-\chi n}$，沿用第 5 节的 $U_n(x)$。在典型 $A$ 原子内作带权覆盖比较，权重为普通名字质量除以该原子上的条件名字质量。有

$$
\frac{\mu(P_n(x))}{\mu_x^A(P_n(x))}
 \mu_x^A(B(x,r_n/2))\le(n+1)^2\mu(U_n(x)).
$$

权重具有零对数速率。解积分后，对任意固定 $\eta>0$，几乎每个 $x\in S$ 最终满足 $\mu(U_n(x))\ge r_n^{d_u+\eta}$，见 [TerminalCost.seen](TheoremBBridge/AmbientSeen.lean)。反向同理，得到 $\mu(V_n(x))\ge r_n^{d_s+\eta}$。

### 6.2　中间坐标与两个端点

选零指数为中间带。沿固定长度 $2l$ 的逆迭代段，记两条轨道在第 $i$ 个移动坐标中的弦长为 $D_i$。三个分量的长度分别记作 $F_i,W_i,V_i$，$D_i$ 是它们的最大值。可取 $s>0$，并由谱间隙保留 $r\ge s,\ t\le-s,\ a>-s,\ b<r$，使

$$
F_{i+1}\le e^{-r}D_i,\qquad W_{i+1}\le e^{-a}D_i,\qquad
D_i=W_i\Rightarrow W_i\le e^bW_{i+1},\qquad
D_i=V_i\Rightarrow V_i\le e^tV_{i+1}.
$$

若 $D_l=F_l>0$，则 $D_{l-1}\ge e^r D_l$。前一步若是中间或末分量占优，就与 $b,t<r$ 矛盾。因此首分量持续占优直到第零步。若 $D_l=V_l>0$，则 $D_{l+1}\ge e^{-t}D_l$。由 $t<a,r$，末分量继续占优直到第 $2l$ 步。中间分量占优时直接用 $W_l$。所以

$$
D_l\le W_l+ e^{-sl}\max(D_0,D_{2l}).
$$

[center_midpoint](TheoremBBridge/AmbientCone.lean) 在返回原距离时计入至多 $e^{3\theta l}$ 的失真，选 $3\theta<s$。把第零步锚定于 $T^l z$，令 $f(x)$ 为时刻 $l$ 读取 $x$ 的中间坐标。有限个图域条件在 $z$ 的某个共同开邻域内成立。对这个邻域内的 $x,y$，有 $\|f(x)\|\le4$ 和

$$
\operatorname{dist}(x,y)\le L_l\|f(x)-f(y)\|
+C(T^l z)e^{-\sigma l}
\max_{\pm}\operatorname{dist}(T^{\pm l}x,T^{\pm l}y),
\qquad \sigma=s-3\theta>0.
$$

其中 $f$ 连续，$C$ 可测且与 $l$ 无关。几何构造见 [AmbientPatch](TheoremBBridge/AmbientPatch.lean)、[AmbientChart](TheoremBBridge/AmbientChart.lean) 和 [center_geometry](TheoremBBridge/AmbientManifold.lean)。

### 6.3　同时计入有限名字和中间坐标

在公共正测度子块上先取第 5.1 节的两向名字，增长参数 $b_0=\sigma/2$，两向常数兼取上界 $K$。选一个 $C\le J$ 的正测度块。再选充分大的固定访问时刻 $l$，使 $JK e^{(b_0-\sigma)l}\le1/2$，且原子块中有正测度的点在时刻 $l$ 进入该块。取其中的支撑点 $z$，以第 6.2 节的开邻域截取正测度部分 $S$。固定 $l$ 后，$L_l$ 以及 $T^{\pm l}$ 的 Lipschitz 常数都不随 $n$ 变化。

若 $U_n(x),U_n(y)$ 相交，正向名字的见证给出第 $l$ 步距离上界 $K e^{b_0 l}\operatorname{dist}(x,y)+O_l(r_n)$。反方向的相交给出第 $-l$ 步相同上界。这里 $\chi$ 同时小于等于两向误差的指数。若另有 $\|f(x)-f(y)\|<2r_n$，则把上述两个估计代入第 6.2 节的不等式，移项得到 $\operatorname{dist}(x,y)<C' r_n$，其中 $C'$ 为固定常数。见 [patch_test](TheoremBBridge/AmbientJoint.lean)。

令 $\nu$ 为 $\mathbb R^m$ 中半径 $6$ 的原点球上的归一化体积。对 $x\in S$，半径 $r_n\le1$，有 $\nu(B(f(x),r_n))=c r_n^m$，其中 $c>0$ 为常数。在 $\mu\otimes\mu\otimes\nu$ 下考察集合

$$
U_n(x)\times V_n(x)\times B(f(x),r_n).
$$

两中心的集合相交即满足上一段的三条条件。因此用无权相交比较，[CenterTest.volume](TheoremBBridge/AmbientVolume.lean) 给出典型中心最终满足

$$
c\,r_n^m\mu(U_n(x))\mu(V_n(x))
\le(n+1)^2\mu(B(x,C' r_n)).
$$

结合第 6.1 节，并把多项式损失吸收到任意小的指数余量中，对每个 $\alpha>d_u+d_s+m$ 得到球质量下界 $r_n^\alpha$。由遍历性几乎每个点沿正向迭代访问 $S$，用相应逆迭代的 Lipschitz 界把下界拉回，允许球半径前的常数依赖于该点。对任意 $\alpha'>\alpha$，常数可再吸收到指数差中。在满测度集上应用 Billingsley 细覆盖估计，然后令两个指数趋于目标值。见 [AmbientHausdorff](TheoremBBridge/AmbientHausdorff.lean)。

这个上界只对中性方向收取至多 $m$ 的维数代价，没有给出这个方向实际携带的维数，也不蕴含有零指数时环境测度正合维。

## 7　几乎处处的局部维数

用闭球定义 $q_x(r)=\log\mu(\overline B(x,r))/\log r$。在满测度集上，每个正半径的球质量为正，商在充分小的正半径上有界，且

$$
d_u+d_s\le\liminf_{r\downarrow0}q_x(r)
\le\limsup_{r\downarrow0}q_x(r)\le d_u+d_s+m.
$$

对于 $0<a<d_u+d_s$，若任意小尺度都有 $q_x(r)<a$，相应闭球质量就大于 $r^a$。这样的支撑点所成集合由细覆盖原理具有至多 $a$ 的 Hausdorff 维数，故由第 5 节知该集合为零测集。对于 $a\le0$，商的非负性直接给出下界。

上界从第 6.3 节的离散半径估计推出。对任意 $b>\alpha>d_u+d_s+m$，选最早使 $c_x r_n\le r$ 的充分大下标 $n$，于是 $r<c_x e^\chi r_n$。足够小时 $r^b\le(c_xe^\chi r_n)^b\le r_n^\alpha$，所以 $q_x(r)\le b$。沿可数列同时取上下界的极限。见 [PointwiseBounds](TheoremBBridge/AmbientPointwise.lean) 和 [general_pointwise_dimension](TheoremBBridge/AmbientLocal.lean)。

## 8　相对于因子的双向下界

设 $\pi:(Y,\nu,F)\to(X,\mu,T)$ 为 Lipschitz 因子，两个系统均为紧黎曼流形上的遍历微分同胚，正反向具有连续导数，正向满足坐标 Hölder 条件。以下处理扩张有零指数且正向、反向均有正指数的情形。假定两个方向都已给出 [TangentComparison](TheoremBBridge/SpectralFactor.lean)，即来自实际切向谱的两组旗标和各自的谱对齐。令 $A,B$ 是扩张上的正反向末层，$D,E$ 是底空间上的对应层，条件维数依次为 $a,b,u,v$。这里底空间取的是按扩张指数对齐的层，若对齐到第零层就取点分割。结论为

$$
\underline{\dim}_{\mathrm H}\nu
\ \ge\ \underline{\dim}_{\mathrm H}\mu+(a-u)+(b-v).
$$

两个括号各等于相应的 $P.\mathrm{gain},Q.\mathrm{gain}$。证明将底空间球质量留在同一个比较式内，因而无需底空间正合维或控制其中性秩。

### 8.1　引入投影分割

用第 5 节的方法在任意正测度 Borel 集中取得共同正测度块 $S$、半径 $r_n=e^{-\chi n}$ 及两个有限观测的名字 $P_n,Q_n$，分别读正、反向的 $0,\dots,n$ 时刻。记 $U_n(y),V_n(y)$ 为在 $S\cap B(y,r_n)$ 能见到的相应名字的原子之并。另取任意一列有限分割 $C_n$，稍后才指定为底空间的网格在 $Y$ 中的原像。在固定典型点 $y$ 处，以下省略 $n,y$，例如 $\nu(P,Q,C)$ 为包含该点的三个原子交的质量，$\nu^A(P)$ 表示条件测度对相应原子的质量。也用 $D,E$ 表示经 $\pi$ 拉回的标签。称一个权重为零速率，是指它最终为正且 $n^{-1}\log w_n\to0$。

[terminal_refinement](TheoremBBridge/AmbientRefinement.lean) 在同一正向截断处另构造快分割 $A'$，它的一步细化由有限观测给出，且一步条件熵等于 KS 熵，且仍具备快分割的局部性质。[projected_cost](TheoremBBridge/ProjectionCost.lean) 将这一性质与底空间谱截断结合，给出
$p(y)=\nu^{A'}_y\{z:D(z)=D(y)\}>0$。反向得到 $B'$ 及 $E$ 的同样结论。$A',B'$ 只用于比较名字的概率，叶上球的维数仍使用原先的 $A,B$。

[refined_rate](TheoremBBridge/AmbientTerminal.lean) 给出 $\nu(P)/\nu^{A'}(P)$、$\nu(Q)/\nu^{B'}(Q)$ 的零速率。还需 $\nu^{A'}(Q)$ 自身具有零速率。事实上 $A'$ 确定细化观测的完整过去，故确定其前 $n+1$ 个过去符号 $R_n$。这些符号的熵率已达 KS 熵，加读任意反向名字 $Q_n$ 也不能超过这个熵率。由 Shannon–McMillan–Breiman 极限以及细条件相对粗条件的似然比较，最终有

$$
\nu(R_n,Q_n)\le \nu(R_n)\,(n+1)^2\,\nu^{A'}(Q_n).
$$

左端与 $\nu(R_n)$ 具有相同指数率，而 $\nu^{A'}(Q_n)\le1$，故所需速率为零。形式证明 [backward_rate](TheoremBBridge/AmbientPast.lean) 对过去符号的端点做了一次平移，用前缀包含和保测性处理长度差。

### 8.2　三项质量比

令 $L_n=(n+1)^2$。用 $J=A'\vee D$，在 $A'$ 条件下先揭示当前 $D$ 原子可知，对所考察的每个有限分割原子 $H$ 有 $\nu^{A'}(H)\ge p(y)\nu^J(H)$。依次比较 $A'\preceq J$ 下的 $Q$ 和 $D\preceq J\vee Q$ 下的 $C$，可得

$$
\nu^{A'}(Q,C)\ge p(y)\nu^{J}(Q)\nu^{J\vee Q}(C)
\ge p(y)L_n^{-2}\nu^{A'}(Q)\nu^D(C).
$$

反向只需比较 $C$。故存在零速率权重 $s_n,t_n$，使得最终有 $\nu^{A'}(Q,C)\ge s_n\nu^D(C)$、$\nu^{B'}(C)\ge t_n\nu^E(C)$。见 [projected_pair 和 projected_single](TheoremBBridge/ProjectionLikelihood.lean)。这里的似然比较都是对包含典型点的原子最终成立，允许 $C_n$ 的原子数随 $n$ 任意增长。

再分别比较 $Q\vee C\preceq A'\vee Q\vee C$ 条件下的 $P$ 和 $C\preceq B'\vee C$ 条件下的 $Q$。链式法则和交集包含关系给出

$$
\begin{aligned}
\nu(P,Q,C)\nu^{A'}(Q,C)&\le L_n\,\nu(Q,C)\nu^{A'}(P),\\
\nu(Q,C)\nu^{B'}(C)&\le L_n\,\nu(C)\nu^{B'}(Q).
\end{aligned}
$$

于是对几乎每个点，充分大 $n$ 满足

$$
w_n\nu^D(C)\nu^E(C)
\le \frac{\nu(P)\nu(Q)\nu(C)}{\nu(P,Q,C)},\qquad
w_n=\frac{s_nt_n}{L_n^2}\frac{\nu(P)}{\nu^{A'}(P)}
                       \frac{\nu(Q)}{\nu^{B'}(Q)}.
$$

$w_n$ 具有零速率。这一步 [triple_weight](TheoremBBridge/AmbientTriple.lean) 保留两个分母中的投影条件质量，后面会同时用到。

### 8.3　从投影网格回到球

取 $C_n$ 来自底空间的有限网格，每个格的直径至多 $K r_n$，用 $M$ 表示 $\pi$ 的 Lipschitz 常数。将三个观测分别在三个独立样本上读取，参照测度为 $\nu^{\otimes3}$。若三个值都与某个 $z\in S\cap B(y,r_n)$ 匹配，前两样本属于 $U_n(y),V_n(y)$，第三样本投影与 $\pi y$ 的距离小于 $K' r_n$，其中 $K'=K+M+1$。因此计数下界 [projected_incidence](TheoremBBridge/AmbientTripleBall.lean) 给出

$$
\frac{\nu(P)\nu(Q)\nu(C)}{\nu(P,Q,C)}
\,\nu(B(y,r_n/2))
\le L_n\,\nu(U_n(y))\nu(V_n(y))\mu(B(\pi y,K' r_n)).
$$

底空间可双 Lipschitz 嵌入有限维欧氏空间，故可用固定有限组平移网格，使每个 $n,y$ 至少有一个网格的当前格包含 $B(\pi y,r_n)$。对于每一个网格，上述两式同时最终成立。条件测度推前公式把拉回标签的条件质量转为底空间条件质量，所以 $\nu^D(C),\nu^E(C)$ 分别不小于 $\mu^D_{\pi y},\mu^E_{\pi y}$ 对这个小球的质量。逐尺度选取网格不改变权重零速率，因为只有固定有限个候选序列。见 [projected_padded](TheoremBBridge/AmbientPadded.lean)。

对任意实数 $e<\underline{\dim}_{\mathrm H}\mu$，几乎处处最终有 $\mu(B(\pi y,K' r_n))\le (K'r_n)^e$。第 5 节对 $U_n,V_n$ 的上界速率为 $-\chi a,-\chi b$，而除去两个底空间条件球质量时各产生 $+\chi u,+\chi v$。因此

$$
\limsup_{n\to\infty}\frac1n\log\nu(B(y,r_n/2))
\le-\chi\bigl(e+(a-u)+(b-v)\bigr)
$$

在 $S$ 上几乎处处成立。由 [le_dimH_relative](TheoremBBridge/AmbientRelative.lean) 对每一个这样的 $S$ 使用质量分布原理，再令 $e$ 升至底空间下 Hausdorff 维数。由于 $S$ 可取在任意给定的正测度 Borel 集内，得到 [PlaqueExpansion.lower_both](TheoremBBridge/AmbientBoth.lean)。最后 [TangentComparison.lower_both](TheoremBBridge/AmbientGain.lean) 代入两组旗标与各自的维数恒等式。
