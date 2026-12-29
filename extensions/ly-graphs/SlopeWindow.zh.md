# 定理 D 的线性扰动与三条不变线

[自动构造入口](TheoremDAutomatic.lean) · [已有三条线时的入口](TheoremDCone.lean) · [双向结论](TheoremDWindow.lean) · [强弧振荡](Slope.zh.md) · [射影丛和局部几何](Vertical.zh.md)

## 定理给了什么

在紧三维黎曼流形 $M$ 上固定一个全局等距标架 $Q_x:W\to T_xM$。取线性模型 $A:W\to W$ 和一组单位特征向量 $e_i=b\mathbf e_i$，其中 $b:\mathbb R^3\to W$ 可逆，$i=0,1,2$。只要求

$$
A e_i=r_i e_i,\qquad
|r_0|<1,\quad |r_1|=1,\quad |r_2|>1 .
$$

向量组可以不正交，特征值允许带负号。设 $f$ 为 $C^2$ 微分同胚，记 $D_x=Q_{fx}^{-1}D_xf\,Q_x$。给定任意角度容差 $\eta>0$，[`SmoothFrame.exists_split`](TheoremBBridge/SlopeWindowCreate.lean) 给出 $\varepsilon>0$。只要每个 $x$ 满足 $\|D_x-A\|<\varepsilon$，就存在按稳定、中心、强不稳定排序的三条连续不变线 $L_i$，它们在标架内与 $\mathbb Re_i$ 的无向弦距离小于 $\eta$。同一组三条线对每个概率测度都满足下文的扩张不等式。

构造这些线用不到遍历性、测度满支撑或预先给出的不变分解。三线的线性无关性和组成标架的步骤也可由 [`SmoothFrame.exists_lineFrame`](TheoremBBridge/SlopeConstruct.lean) 配合逐点扩张顺序得到。

## 为什么中心线也能通过压缩构造

在特征基坐标中使用最大范数。令 $B_x=b^{-1}D_xb$，把第 $i$ 行的误差写成

$$
R_i(x,v)=(B_x v)_i-r_iv_i.
$$

记 $\gamma=\min(1-|r_0|,|r_2|-1)>0$。[`Cone.tolerance`](TheoremBBridge/SlopeWindowBasis.lean) 选取

$$
\delta=\min\left(\frac{\gamma}{4},
             \frac{\eta\gamma}{4(1+\|b\|)}\right),
\qquad
\varepsilon_0=\frac{\delta}{1+\|b^{-1}\|\|b\|}.
$$

当导数误差小于 $\varepsilon_0$ 时，$|R_i(x,v)|\le\delta\|v\|_\infty$ 且 $3\delta<\gamma$。这就是 [`Cone.Narrow`](TheoremBBridge/SlopeWindowCone.lean) 的主要内容。

固定要构造的第 $j$ 条线，在第 $j$ 个坐标等于 $1$ 的仿射图中寻找连续代表 $p$。不变性应为 $B_xp(x)=(B_xp(x))_j p(fx)$。令

$$
C_i(x,p)=R_i(x,p(x))-R_j(x,p(x))p_i(fx).
$$

各个非主坐标应满足 $r_j p_i(fx)-r_i p_i(x)=C_i(x,p)$。根据哪个系数绝对值更大，分别解出前一步或后一步的未知量。[`Cone.update`](TheoremBBridge/SlopeWindowResidual.lean) 定义

$$
(T_j p)_i(x)=
\begin{cases}
\bigl(r_i p_i(f^{-1}x)+C_i(f^{-1}x,p)\bigr)/r_j & i<j,\\
1 & i=j,\\
\bigl(r_j p_i(fx)-C_i(x,p)\bigr)/r_i & i>j .
\end{cases}
$$

每个分母都是所比较的两个系数中绝对值较大的一个，因此都非零。对于中心线，稳定坐标和强不稳定坐标恰好使用相反的时间方向。

在连续函数空间 $C(M,\mathbb R^3)$ 的闭单位球上，$C_i$ 关于 $p$ 的 Lipschitz 常数至多为 $3\delta$。其中一项来自 $R_i$，另两项来自乘积之差。于是 $T_j$ 的压缩常数可统一取为

$$
K=\max_{i<k}\frac{|r_i|+3\delta}{|r_k|}<1.
$$

由于 $T_j0$ 的非主坐标全为零，这也说明 $T_j$ 保持闭单位球。[`update_lip`、`update_le`、`update_fixed`](TheoremBBridge/SlopeWindowUpdate.lean) 分别核对压缩性、闭球不变性和不动点方程。[`Narrow.exists_line`](TheoremBBridge/SlopeWindowFixed.lean) 应用压缩映射定理。最后取 $L_j(x)=\mathbb R Q_x b p(x)$。[`SmoothFrame.invariant_span`](TheoremBBridge/SlopeWindowCreate.lean) 验证切丛截面的连续性以及微分不变性。

## 从不动点到角度和指数

非主坐标满足 $|C_i(x,p)|\le 2\delta$。在 $|p_i|$ 的最大点使用不动点方程，若 $i<j$ 则把方程移到该点的原像，若 $i>j$ 则就在该点使用。因此

$$
\gamma\|p-\mathbf e_j\|_\infty\le 2\delta .
$$

[`SmoothFrame.near_column`](TheoremBBridge/SlopeWindowNormalize.lean) 将 $bp$ 归一化为单位向量 $v$，用三角不等式得到

$$
d_\pm(v,e_j)=\min(\|v-e_j\|,\|v+e_j\|)
\le 2\|b\|\frac{2\delta}{\gamma}<\eta .
$$

写 $s,c,u$ 为三条线在同一点的一步扩张因子，$d_i$ 为其中第 $i$ 个。由 [`action_norm_error`](TheoremBBridge/SlopeWindowBounds.lean)，

$$
|d_i-|r_i|| \le \|D_x-A\|+\|A\| d_\pm(v_i,e_i).
$$

进一步把导数误差与角度容差都限制在 $\gamma/(4(1+\|A\|))$ 内。令 $q=\gamma/4$，则 $s\le 1-3q$、$|c-1|\le q$、$u\ge 1+3q$。由于 $0<q<1$，逐点有

$$
s<c<u,\qquad s<1<u,\qquad s<c^2<u.
$$

取对数再对概率测度积分，得到 [`RateWindow`](TheoremBBridge/SlopeWindowRates.lean) 的严格间隙 $\chi_s<2\chi_c<\chi_u$。若 $\chi_c>0$，取 $a=\chi_u$、$c_*=\chi_c$。若 $\chi_c<0$，反转时间并取 $a=|\chi_s|$、$c_*=|\chi_c|$。两种情形均得到 $0<2c_*<a$。这一论证允许 $\chi_c=0$，零中心时不能使用定理 D 的两条非零分支。

## 在 Lean 中怎样使用

在 [`TheoremDAutomatic`](TheoremDAutomatic.lean) 的参数环境下，给定射影模型 `P`，可以写

```lean
obtain ⟨ε,hε,h⟩ := P.theoremD_automatic Q b A r hA hu hs hc hf
obtain ⟨L,hL,hμ⟩ := h f hD
have rates := (hμ μ).1
have branches := (hμ μ).2 he hv
```

其中 `hD` 是上述导数误差界，`he` 为 $f$ 对 $\mu$ 遍历，`hv` 为 $\mu\ll\mathcal H^3$。最后一行得到 [`GraphConclusion`](TheoremBBridge/VerticalWindow.lean)，分支 `branches.1` 与 `branches.2` 分别用于正中心和负中心。

在这个入口，应用某个分支还需对应的中心指数符号、连续依赖于起点和参数的 [`StrongArcs`](TheoremBBridge/SlopeArcs.lean)、相应方向的 [`FlatLift`](TheoremBBridge/VerticalFlat.lean) 以及 [`HasGraphDisks`](TheoremBBridge/VerticalGraphs.lean)。图盘以特征基对偶坐标中的中心和对应的强方向为坐标，只要求在正外测度的起点集存在。`theoremD_automatic_immersed` 另允许任意在模型中心上非零的高度泛函，并改用 `HasImmersedDisks`。这些几何输入与上面的三条线构造分开。

[`PositiveConclusion` 和 `NegativeConclusion`](TheoremDWindow.lean) 给出中心图测度的下 Hausdorff 维数严格大于 $3$、整图下盒维至少为 $3+c_*/a$，以及对每个 $c_*<t<a$ 的几乎处处振荡指数 $1-c_*/a$。其中精确维数和内在公式的分支另要求 $C^{2+\beta}$ 正则性，$0<\beta\le1$。

## 若三条不变线已经给定

[`TheoremDCone`](TheoremDCone.lean) 处理要和预先指定的三条线核对的情形。这里使用遍历性与满支撑。对任意一条给定的线，取所有点上可能占优（坐标绝对值最大）的下标中最大的一个。行误差界说明该坐标一旦占优，下一步就严格超过所有更低下标。因此它占优的闭集正向不变且有非空内部。满支撑给出正测度，遍历性将其提升到满测度，再由闭性与满支撑得到整个底空间。归一化后，压缩估计保证同一坐标图内的连续解唯一。`theoremD_relabel` 因而可将三条互异的线统一重排，`theoremD_cone` 则在指数已严格排序时保持原次序。
