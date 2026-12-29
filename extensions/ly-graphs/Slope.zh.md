# Theorem D 中心线沿强不稳定弧的振荡

[三条不变线的入口](TheoremBBridge/SlopeIntrinsic.lean) · [强弧的几何条件](TheoremBBridge/SlopeArcs.lean) · [几何入口](TheoremBBridge/SlopeGeometry.lean) · [两组斜率比较](TheoremBBridge/SlopeComparisons.lean)

## 结论和参数

令 $f$ 为紧连通三维黎曼流形上的 $C^2$ 微分同胚，$\mu$ 为遍历不变概率。选定一个 $C^1$ 等距切丛平凡化 $Q$。慢、中心、快三条连续不变线依次记为 $L_0,L_1,L_2$，用 $J_i(x)$ 表示 $Df_x$ 在该线上的长度伸长率。假设每点都有

$$
J_0(x)<J_1(x)<J_2(x),\qquad J_2(x)>1.
$$

记 $c=\int\log J_1\,d\mu>0$，$a=\int\log J_2\,d\mu$。将 $L_1(x)$ 的两个单位向量用 $Q_x^{-1}$ 搬到固定空间，得到无向观测 $\ell(x)$。两点集间的 Hausdorff 距离恰为 $\min(\|v-w\|,\|v+w\|)$。任意选取单位生成元的符号，都得到同一个连续观测，见 [SlopeDirection](TheoremBBridge/SlopeDirection.lean) 和 [SlopeObservation](TheoremBBridge/SlopeObservation.lean)。

在下述强弧和典型小盘条件下，固定任意 $c<t<a$，[SmoothFrame.ae_oscillation_of_arcs](TheoremBBridge/SlopeGeometry.lean) 证明对 $\mu$ 几乎处处的 $x$ 有

$$
\lim_{r\downarrow0}\frac{\log\sup_{y\in B^t_r(x)}d_H(\ell(x),\ell(y))}{\log r}
=1-\frac ca.
$$

这里的 $B^t_r(x)$ 使用 [leafBall](../pesin/PesinBridge/CLength.lean) 的内蕴距离和反向管拓扑。截面维数增益还用到 $a-c<t$，而振荡极限本身只要求 $c<t<a$。量词顺序为每个固定阈值对应一个满测集。

## 如何使用真实强弧

[StrongArcs](TheoremBBridge/SlopeArcs.lean) 要求统一的 $R>0$。令 $\gamma_x(s)=\mathrm{arc}(x,s)$ 经过 $x=\gamma_x(0)$，在 $[-R,R]$ 上单射，各点附近为 $C^1$ 单位速曲线，速度属于快线。还需验证

$$
f^{-1}\gamma_x([-R,R])\subseteq\gamma_{f^{-1}x}([-R,R]).
$$

若已有局部不变的强不稳定叶，可在同一叶上取以中心为零的弧长参数。对长度不超过 $R$ 的一侧子弧，逆像的长度至多是原长乘以 $1/\min J_2<1$。验证逆像沿所选局部分支延拓即可得到集合包含。对于振荡入口还须给出弧族的联合连续性，Lean 的接口在 $M\times\mathbb R$ 上表述该条件。

* [SlopeInverse](TheoremBBridge/SlopeInverse.lean) 用紧区间上的单射性恢复逆坐标的连续性。取值域的流形图后，非零速度给出曲线微分的线性左逆，从复合映射的可微性推出逆坐标可微。
* [SlopeArcSpeed](TheoremBBridge/SlopeArcSpeed.lean) 将区间缩为原来的一半。单位速度给出弧长上界，一步链式法则给出逆坐标 $b_x$ 满足 $|b'_x(s)|J_2(f^{-1}\gamma_x(s))=1$。由此得到现成的 `D.parameter` 和 `D.unitSpeed hL hu`，分别满足 `ArcParameter` 与 `UnitSpeed`。
* [SlopeConstruct](TheoremBBridge/SlopeConstruct.lean) 从三条线自动构造 `LineFrame`。严格支配迫使任何线性关系中的快系数都小于其余系数绝对值之和乘以任意高次的收缩因子。剩下两列由一次伸长率比较排除依赖。对所有可能的单位生成元和单位坐标向量取紧集最小值，得到一致的逆基范数上界。

## 斜率误差和内蕴球

[平凡化导数](TheoremBBridge/SlopeDerivative.lean) $A(x)=Q_{fx}^{-1}Df_xQ_x$ 在单位向量上一致 Lipschitz。记各列的带符号伸长为 $d_i(x)$，故 $|d_i(x)|=J_i(x)$。将 $y$ 的中心向量写入 $x$ 的三列基，除以中心分量，得到快斜率 $u(x,y)$ 和慢斜率 $s(x,y)$。当 $x,y$ 及 $fx,fy$ 均充分接近时，[Motion.signed_step](TheoremBBridge/SlopeMotion.lean) 给出

$$
\left|u(fx,fy)-\frac{d_2(x)}{d_1(x)}u(x,y)\right|\le Kd(x,y),\qquad
|s(fx,fy)|\le\theta |s(x,y)|+Kd(x,y),\quad\theta<1.
$$

误差来自 $A(y)-A(x)$。保留比值的符号可以处理翻转。对相近的过去轨道，[快线的横向递推](TheoremBBridge/SlopeFastGap.lean) 和 [对数畸变](TheoremBBridge/SlopeFastLog.lean) 给出单步 $\log J_2$ 的差值控制。沿逆弧迭代后，[SlopeDistortion](TheoremBBridge/SlopeDistortion.lean) 将畸变压在统一的几何级数界内。

从紧性只取 $0<\tau\le\log\min J_2$。阈值 $t$ 可以大于 $\tau$。[SlopeTube](TheoremBBridge/SlopeTube.lean) 对有限段使用一致收缩，长时间段使用典型原点的反向乘积增长率 $a$ 和有界畸变。[SlopeBand](TheoremBBridge/SlopeBand.lean) 将快盘切空间识别为指数严格大于 $t$ 的子空间之和，此处维数为一。于是 [SlopeLocal](TheoremBBridge/SlopeLocal.lean) 由一维区间的介值性推出短弧覆盖小内蕴球。覆盖半径允许依赖 $x$。

## 回访块和仍需落实的几何

在回访集 $G$ 上，需要 $Q_0\ge1$、$0\le q<1$，使每个 $y\in G$ 和 $n\ge0$ 都满足

$$
1\le Q_0 q^n\prod_{j=1}^n J_1(f^{-j}y).
$$

[SlopePast](TheoremBBridge/SlopePast.lean) 和 [SlopeRates](TheoremBBridge/SlopeRates.lean) 取 $q=e^{-c/2}$，以整数 $Q_0$ 给出递增闭块，其并为满测集。这个结论本身不能保证给定小盘落在某个固定块的限制测度支撑内。振荡入口使用 [CenterArc.Patch](../pesin/PesinBridge/DArcEstimates.lean) 的典型小盘、提升中心线、横截图表示和支撑条件，取得足以克服斜率误差的正测回访集。[SlopeScale](TheoremBBridge/SlopeScale.lean) 则允许用统一倍数把弦距比较转移给图上的距离。

这一组定理从给定的平凡化、三条受支配的不变线、强弧及典型小盘出发。若从具体的环面小扰动开始，仍须构造上述几何对象，验证遍历性、正中心指数及所需的支撑条件。振荡极限本身没有要求 $\mu$ 对体积绝对连续，调用完整维数定理时还需检查其单独的测度与射影丛正则性假设。
