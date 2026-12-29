# Theorem A 的单个快叶分割证明

入口为 [TheoremA.lean](PesinBridge/TheoremA.lean) 中的 `InvariantGraphs.theoremA`。以下用 $d$ 表示基底维数，对应 Lean 中的 $k$。设 $\nu=\Phi_*m$，$a$ 是正基底指数，$b$ 是图测度下的最大垂直指数，$b<a$。在 $a$ 下方取共同正谱隙中的阈值 $\tau$，使 $b<\tau$。两边由严格反向衰减率定义的快叶正好对应所有不小于 $a$ 的指数。

[零损失定理](PesinBridge/TheoremAZero.lean) 已经给出 $\Delta=h_m(f,W_f)-h_\nu(F,W_F)\ge 0$、饱和性判据与整叶正则性。以下说明如何由 $\Delta>0$ 同时推出

$$
0<b<a,\qquad
\dim_H\Phi(M)\ge\underline{\dim}_H\nu\ge
d+(1/b-1/a)\Delta>d,\qquad
\underline{\dim}_B\Phi(M)\ge d+1-b/a.
$$

证明只跟踪所选的快叶。无需假设各级条件测度存在局部维数，也不需要末级不稳定熵等于系统熵。

## 1. 在同一谱隙内选择快分割

固定 $\max(0,b)<c<s<a$ 且 $s>\tau$，再取 $s<t<a$。[WindowCut](PesinBridge/WindowCut.lean) 在 $t$ 处重新选取基底递增分割 $\xi$，并在基底上用 $\eta$ 表示图上快分割的拉回。几乎处处，在同一个 $\xi$ 原子内，$\eta$ 区分的是提升点所属的 $F$ 快叶。由于快叶在这个谱隙内不变，新分割实现的部分熵差仍为 $\Delta$。

记 $C_j(x)=\{y:\xi(f^j y)=\xi(f^j x)\}$。每个 $C_j$ 都细分前一级。[LabelRateDiameter](PesinBridge/LabelRateDiameter.lean) 通过回归证明，对几乎每个 $x$，所有充分大的 $j$ 都满足
$C_j(x)\subseteq\overline B(x,e^{-sj})$。这里的起始时刻可在覆盖满测集的可测块上取成常数。

## 2. 垂直谱控制有限时间的图上距离

设 $\max(0,b)<u<c$。选 $0<\epsilon<u$ 足够小，使 $u+\epsilon<c$ 和 $t-\epsilon>\max(c,\tau)$。令 $v_i=d_N(\Phi f^{-i}x,\Phi f^{-i}y)$，其中 $\xi(x)=\xi(y)$。在适当的可测块上，[WindowSmooth](PesinBridge/WindowSmooth.lean) 与 [WindowTrackingStep](PesinBridge/WindowTrackingStep.lean) 给出正系数 $L_i$，使得 $v_{i+1}$ 足够小时

$$
v_i\le L_i v_{i+1}+D e^{-ti},\qquad
\prod_{h=i}^{k-1} L_h\le C e^{u(k-i)+\epsilon i}.
$$

这里 $D$ 包含了基底原子的反向收缩常数。证明中的次序很重要。

1. [WindowTangent](PesinBridge/WindowTangent.lean) 取垂直核的一组正交基，将逐向量的指数上界化为整个核的算子范数上界。所选长迭代的起始长度可依赖点。
2. [WindowSecant](PesinBridge/WindowSecant.lean) 比较近点。若割线几乎垂直，则用长迭代的垂直导数控制像距。另一个情形下，像距可由投影距离乘以一个常数控制。
3. [WindowSelection](PesinBridge/WindowSelection.lean) 在大测度集合上选出同一迭代长度、半径和常数。其余点用全局 Lipschitz 界。将代价除以迭代长度后，平均值仍可取到小于 $u$。
4. [WindowBlocking](PesinBridge/WindowBlocking.lean) 以单步对数距离比减去其滑动平均作修正。连续相加时只剩两端的有界误差。[WindowBirkhoff](PesinBridge/WindowBirkhoff.lean) 控制每个反向时间段的总和。这一步允许多维垂直方向，避免把最大指数替换为单步算子范数对数的积分。

若 $v_j\le 2 e^{-cj}$，[WindowGeometry](PesinBridge/WindowGeometry.lean) 从 $j$ 向后递推，逐步验证局部半径条件。在同一块上，所有充分大的 $i\le j$ 满足

$$
v_i\le 2 C e^{-(c-u)j}+R e^{-(t-\epsilon)i}.
$$

固定 $i$ 后令 $j\to\infty$。一对端点可以随 $j$ 移动，只需常数受控且两端分别收敛。极限点的提升属于同一快叶，因为 $t-\epsilon>\tau$。这正是 `WindowTracking` 需要的结论。

## 3. 从条件概率到图上小球

把下一个基底标签 $\xi\circ f$ 作有限编码 $g$。记 $P_i(x)=m_x^\xi(g=i)$，$Q_i(x)=m_x^\eta(g=i)$。给定 $D_0<\Delta$，[LabelRateTest](PesinBridge/LabelRateTest.lean) 选取编码，使

$$
\int \log\frac{Q_{g(x)}(x)}{P_{g(x)}(x)}\,dm(x)>D_0.
$$

在 $\eta$ 的快叶编码和跟踪估计同时成立的满测集内，取大测度紧集 $K$，使 $Q$、基底标签和块编号在 $K$ 上都连续。设 $\Phi x,\Phi y$ 属于同一个半径 $e^{-cj}$ 的球，$z=f^jx$ 与 $w=f^jy$ 都属于 $K$，且 $\xi(z)=\xi(w)$。当 $j$ 足够大时，$Q_i(z)$ 与 $Q_i(w)$ 逐项相差任意小。否则取收敛子列，第二节的极限结论说明两极限点提升到同一条快叶。两极限点的基底标签相同，故 $\eta$ 标签也相同，从而它们的 $Q$ 值相同，和连续性矛盾。

[WindowTracking](PesinBridge/WindowTracking.lean) 在紧集内使用上述似然比，在其外使用小正常数。再扣除统一的对数归一化代价，得到可积函数 $W$ 且 $\int W\,dm\ge D_0$。对固定的初始图球，在每个 $C_j$ 上，$e^{W\circ f^j}$ 在球内可由仅依赖下一标签的函数控制，后者在当前原子上的条件积分至多为一。[WindowTower](PesinBridge/WindowTower.lean) 用条件测度的塔式性质，由后往前乘起这些估计。支配函数可以逐原子选取。

取 $r=e^{-cn}$，$l=\lceil cn/s\rceil$。从 $l$ 到 $n-1$ 的权重乘积在典型点至少为 $r^{-q}$，其中 $q<(1/c-1/s)D_0$。这是对两段前缀分别应用 Birkhoff 定理的结果。一个初始图球投影到半径 $\operatorname{Lip}(\pi)r$ 的基底球，与好集相交的相应 $C_l$ 均落入再放大 $r$ 的基底球。因此在可测好集 $E$ 上

$$
m\big(E\cap\Phi^{-1}\overline B(\Phi x,r)\big)
\le r^q\,m\big(\overline B(x,(1+\operatorname{Lip}(\pi))r)\big).
$$

[WindowDimension](PesinBridge/WindowDimension.lean) 和 [GraphBallWindow](PesinBridge/GraphBallWindow.lean) 由 $m\ll\mathcal H^d$ 推出 $\underline{\dim}_H\nu\ge d+q$。若 $b\le 0$，可取 $c\downarrow 0$ 导致维数无界，与紧黎曼流形的有限维数矛盾。于是 $b>0$，再令 $c\downarrow b$、$s\uparrow a$、$D_0\uparrow\Delta$ 即得所需下界。

## 4. 下盒维数

若几乎每个基底原子中的条件几乎所有点都提升到中心的快叶，条件不变性就给出零损失。因此正损失提供正测度的一批中心，每个中心都有同一基底原子内的伙伴，其提升在另一条快叶上。第二节的极限结论对固定点对给出 $v_n\ge e^{-cn}$ 对所有充分大的 $n$ 成立，而基底距离至多为 $e^{-sn}$。

[WindowSeparation](PesinBridge/WindowSeparation.lean) 把起始时刻统一到正测度集合上。对 $\theta>c/s$，在时间区间 $((-\log r)/s,\,\theta(-\log r)/c)$ 中回归此集合，就得到距中心小于 $r$ 的伙伴，图上距离至少为 $r^\theta$。黎曼距离允许用长度小于 $r$ 的路径连接它们。[WindowExcursion](PesinBridge/WindowExcursion.lean) 因而给出所有充分小尺度上的连续振幅。

[WindowPacking](PesinBridge/WindowPacking.lean) 将基底测度限制到有统一球质量上界的正测度块，再应用 [GraphPacking](../../SmoothDynamics/GraphPacking.lean) 的覆盖计数。取 $\theta\downarrow b/a$，得到下盒维数结论。整个论证没有断言图测度精确维，也没有求出振幅的精确指数。
