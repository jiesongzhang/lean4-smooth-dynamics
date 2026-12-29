# 中心图的维数与振荡

本目录有两个不同层次的结果。

* [DRegularity](PesinBridge/DRegularity.lean) 中的 `no_gain_leaf_Lipschitz_C1` 在下面列出的假设下已经证明，可以独立于 Shub–Wilkinson 应用使用。
* [DCenter](PesinBridge/DCenter.lean) 中的 `theoremD_of_slope_comparisons` 把论文 Theorem D 的前三个结论归结为具体的几何输入。目前仍需从 $L\times\mathrm{id}$ 的小扰动证明这些输入。

## 提升映射只需 $C^1$ 的维数判据

基底是紧连通的 $k$ 维无边界光滑黎曼流形，$f$ 为 $C^{1+\alpha}$ 微分同胚，$\mu$ 为遍历不变概率且 $\mu\ll\mathcal H^k$。总空间为紧光滑黎曼流形，$F$ 及其逆为 $C^1$。投影为 $C^1$，连续截面 $\Phi$ 满足 $\Phi f=F\Phi$。选取 $0<t<a$，几乎处处 $a$ 是不小于 $t$ 的最小基底指数。设 $b<t$，对每个 $s>b$，在典型图点 $z$ 及所有充分大的 $n$ 有

$$
\left\|D_z F^n\big|_{\ker D_z\pi}\right\|\le e^{sn}.
$$

若 $\underline{\dim}_H\Phi_*\mu\le k$，则对几乎每个 $x$，存在 $L_x<\infty$，使所有充分小的 $r$ 满足

$$
\sup_{y\in B^t_r(x)}d(\Phi x,\Phi y)\le L_x r.
$$

这里是以 $x$ 为中心的点态估计。半径和常数都可以依赖于中心。下述证明避免在 $C^1$ 的总空间上使用光滑熵公式。

1. [DVerticalGrowth](PesinBridge/DVerticalGrowth.lean) 从垂直导数的增长上界得到沿反向轨道的距离递推。基底快分割由 [FastEntropyFormula](PesinBridge/FastEntropyFormula.lean) 构造，它的条件测度在中心附近有满支撑。
2. 在同一个基底原子内，根据提升点反向是否足够快地靠近来细分。选取 $b<u<c'<\tau<t$，其中 $u>0$。若在越来越早的时刻 $-j$ 两个截面值间距至多 $2e^{-c'j}$，则在跟踪常数有界的块上，极限点对属于同一条 $\tau$ 快集。[DFastClosed](PesinBridge/DFastClosed.lean) 用这一性质证明快关系在可数个紧块两两之间是闭的。[DFastLabel](PesinBridge/DFastLabel.lean) 检验各截面与可数个闭集是否相交，得到可测编码。[DFastCode](PesinBridge/DFastCode.lean) 加入过去的编码，得到递增细分。
3. 若细分造成严格的信息损失，就能在基底上用图像小球预测有限个下一步标签。[DGain](PesinBridge/DGain.lean) 调用 Theorem A 的小球估计得出严格维数增益。因此无增益时，基底条件测度几乎所有伙伴都提升到同一快集。[DFastSupport](PesinBridge/DFastSupport.lean) 再次利用反向跟踪把结论扩到整个局部快叶片。
4. [DFastLip](PesinBridge/DFastLip.lean) 对快伙伴迭代距离递推。末项因 $\tau>u$ 而消失，基底位移的贡献由公比 $e^{u-t}<1$ 的几何级数控制。[DBase](PesinBridge/DBase.lean) 证明典型中心的内蕴球包含在半径与 $r$ 成正比的反向管内，得到上述点态估计。

## 应用于中心图的条件定理

令 $0<c<a$、$a-c<t<a$，并取使得 $a$ 是快方向最小指数的 $t$。在 $k=3$ 时，入口定理推出

$$
\underline{\dim}_H\nu_c>3,\qquad
\underline{\dim}_B\Gamma_c\ge 3+c/a,\qquad
\lim_{r\downarrow0}\frac{\log\omega_c(x,r)}{\log r}=1-c/a
\quad(\mu\text{ 几乎处处}).
$$

证明先得振荡下界和上界，进而得到下盒维。若下 Hausdorff 维没有增加，上面的 $C^1$ 判据就会给出点态 Lipschitz 估计，与指数小于一矛盾。这条推导不需要论文附录中的带权挖孔估计。

| 已证明的步骤 | 具体系统还要供应的输入 |
| --- | --- |
| [DArcCenter](PesinBridge/DArcCenter.lean) 和 [DArcSingular](PesinBridge/DArcSingular.lean) 证明每条提升中心弧的迭代长度至多线性增长，正中心指数集在该弧上弧长为零 | 逐步竖直位移有界，连续中心线横截水平面，提升弧与导数满足不变关系 |
| [DArcWitness](PesinBridge/DArcWitness.lean) 由 Grönwall 与横截图形给出超过任意固定常数的割线，[DArcEstimates](PesinBridge/DArcEstimates.lean) 取得正测回访集 | 典型中心不稳定小盘、中心流与强叶的图表示，且所选小盘落在一个有统一估计的块的限制测度支撑中 |
| [DVerticalCharts](PesinBridge/DVerticalCharts.lean) 对真实迭代求导得到垂直谱 $\{s-c,a-c\}$ 和所需的算子上界 | 三条不变线及其指数，射影坐标与真实纤维作用的局部共轭，坐标微分的双向次指数失真 |
| [DSlopeComparisons](PesinBridge/DSlopeComparisons.lean) 求和稳定与不稳定斜率递推，[DOscillation](PesinBridge/DOscillation.lean) 从回访和两个增长率推得精确振荡指数 | 强弧反拉的畸变估计、逐步带符号斜率递推和误差、斜率与角距离的比较 |
| [DFromAngle](PesinBridge/DFromAngle.lean) 给出两个维数结论 | 角度由方向空间距离表示，且不超过图像距离，射影丛具备所列流形与正则性结构 |

第一行可直接在覆盖空间上工作。若提升每步的竖直位移至多为 $D$，弧的切向量范数不超过竖直分量绝对值的 $K$ 倍，则迭代弧长度至多为 $K(|z_1-z_0|+2Dn)$。这里 $z_0,z_1$ 是初始弧的两个端点高度。这一步无需假设存在长度一致有界的完整中心圆。

[联合工程](../ly-graphs/CenterGraphs.zh.md) 从扰动假设构造这些数据，处理正负两种中心指数，并证明更高正则性下的图测度精确维数公式。
