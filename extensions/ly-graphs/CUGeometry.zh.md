# 具体环面模型与中心不稳定曲面

[定理 D 的谱条件入口](TheoremBBridge/CUAutomorphism.lean) 允许直接给出
$A\in\mathrm{GL}(2,\mathbb Z)$，并要求其复谱避开单位圆。
[CUBlockSpectrum](TheoremBBridge/CUBlockSpectrum.lean) 证明该条件等价于
$$
  1+\det A<|\operatorname{tr} A|.
$$
行列式为 $1$ 时，条件是迹的绝对值大于 $2$。行列式为 $-1$ 时，只需迹非零。
[CUHyperbolic](TheoremBBridge/CUHyperbolic.lean) 由介值定理找出两个实根。
[CULattice](TheoremBBridge/CULattice.lean)、[CUEigen](TheoremBBridge/CUEigen.lean)
和 [CUProduct](TheoremBBridge/CUProduct.lean) 给出整数格上的正反作用及归一化特征基。
三个坐标按稳定、中心、不稳定排列，保留特征值的符号。

## 几何与测度

- [CUTorusAtlas](TheoremBBridge/CUTorusAtlas.lean) 使用三个周期为 1 的圆的积拓扑。
  覆盖 $\mathbb R^3\to\mathbb T^3$ 由逐坐标取模得到。
  [CUTorusSmooth](TheoremBBridge/CUTorusSmooth.lean)
  证明每个换图在局部是平移，故切坐标变换是恒等。
  [CUTorusFrame](TheoremBBridge/CUTorusFrame.lean) 给出光滑平凡化及逆映射。
- [CUTorusMetric](TheoremBBridge/CUTorusMetric.lean) 在上述标架中选取欧氏内积，
  用黎曼长度距离赋予环面度量。后面系数空间中的最大范数只用于轨道估计。
  [CUTorusLipschitz](TheoremBBridge/CUTorusLipschitz.lean)
  证明覆盖全局非扩张，逆分支在小球上非扩张。
- [CUTorusVolume](TheoremBBridge/CUTorusVolume.lean) 将半开单位立方体上的勒贝格测度推到环面，
  得到概率 $\lambda$。[CUTorusHaar](TheoremBBridge/CUTorusHaar.lean)
  证明它是三个标准圆测度的乘积，且由未扰动乘积映射保持。
  [CUTorusHausdorff](TheoremBBridge/CUTorusHausdorff.lean)
  由平移等距和 Haar 测度唯一性证明
  $\lambda=\mathcal H^3/\mathcal H^3(\mathbb T^3)$，分母有限且为正。
- [CUTorusSplit](TheoremBBridge/CUTorusSplit.lean) 用
  $(x_0,x_1,x_2)\mapsto((x_0,x_2),x_1)$ 将具体模型与
  $\mathbb T^2\times S^1$ 对应。该同构保持体积，并把未扰动映射共轭为
  $A\times\mathrm{id}$。
  [TorusWindow](TheoremBBridge/TorusWindow.lean)
  将扰动条件写成 $(f,Df)$ 在连续映射空间积中的一致距离球。
  导数矩阵在全局正交标架中计算。

## 加权逆轨道

设 $F$ 为特征基坐标中的提升，$|r_0|<1=|r_1|<|r_2|$，取
$\rho=(|r_0|+1)/2$。固定 $x$，研究所有满足
$$
  \sup_{n\ge0}\rho^n\|F^{-n}y-F^{-n}x\|_\infty<\infty
$$
的 $y$。令 $p_n=F^{-n}x$，定义
$$
 B_n(v)=\rho^{n+1}\big(F(p_{n+1}+\rho^{-(n+1)}v)-F(p_{n+1})\big).
$$
[CUFixed](TheoremBBridge/CUFixed.lean) 和 [CUOrbit](TheoremBBridge/CUOrbit.lean)
在有界序列空间求解 $B_n(v_{n+1})=\rho v_n$。在第零层指定
$(v_{0,1},v_{0,2})=s$。第 0 坐标从下一层向当前层更新，其余两坐标将
$B_n$ 的对角主项移到左边后反向更新。逐行误差 $\delta$ 足够小时，
统一收缩常数可取
$$
 K=\max\{(|r_0|+\delta)/\rho,\ \rho+\delta\}<1.
$$
唯一不动点给出 $G_x(s)=x+v_0$，其所有加权位移都不超过 $\|s\|_\infty$。
[CUGraph](TheoremBBridge/CUGraph.lean) 证明逆命题及重定心恒等式
$G_{G_x(s)}(t)=G_x(s+t)$。

[CULimit](TheoremBBridge/CULimit.lean) 先把不动点迭代截断在有限步，
再用 $K^m$ 控制第 $m$ 步后的误差，得到逐层参数连续性。
[CUField](TheoremBBridge/CUField.lean) 将差商写成另一组满足相同界的不动点，
其逐层极限解线性化方程。
[CUPlane](TheoremBBridge/CUPlane.lean) 由方向导数与 Lipschitz 估计得到
连续的 Fréchet 导数，其投影到第 1、2 坐标是恒等，故每一点均为浸入点。

[CUFoliation](TheoremBBridge/CUFoliation.lean) 用每个曲面与第 0 坐标轴的交点
作为标记。该标记与两个自由坐标给出覆盖空间的全局同胚。
[CUCrossing](TheoremBBridge/CUCrossing.lean) 证明第 0 坐标的 Lipschitz 常数至多为
$K$，从而与互补强稳定图恰有一个交点。
[CUIntersection](TheoremBBridge/CUIntersection.lean) 证明交点随两基点联合连续。
这些全局交点结论位于覆盖空间。

## 不变线的唯一性

[CUFlags](TheoremBBridge/CUFlags.lean) 从一个切空间上的迭代长度 $g_n$
恢复子空间 $S_v=\{u:g_n(u)=o(g_n(v))\}$。
若三个非零向量按增长严格排序，维数约束迫使中间向量和最快向量对应的
$S_v$ 分别为一维和二维。反时间给出另一对空间，两个二维空间的交是中心线。
[CUCanonical](TheoremBBridge/CUCanonical.lean) 通过紧致性将逐点严格膨胀比转化为
统一的几何衰减。由此，两组三条连续不变线只要满足相应的速率窗口，就逐点相同，
比较时允许使用不同的概率测度。

## 同一满测集上的角振荡

[CUFinalAngle](TheoremBBridge/CUFinalAngle.lean) 先在所有有理阈值的满测集上取交。
若 $p<t<q$，阈值增大会收紧每一步的逆向管条件，故半径相同的内在叶球满足
$B_q(x,r)\subseteq B_t(x,r)\subseteq B_p(x,r)$。在阈值 $q$ 处，
正的极限指数保证充分小半径上的振荡为正。于是可对三者取对数，
除以 $\log r<0$ 后，两个端点的估计同时控制整个区间的比值。
得到的收敛在每个紧子区间上一致，允许阈值在该紧子区间内随半径改变。

[theoremD_final](TheoremBBridge/CUFinal.lean) 把上述结论与中心圆、
两族强弧及其局部曲面、图测度维数和图集下盒维数放在同一组唯一不变线上。
所用中心圆、强弧与局部曲面均在选取概率测度之前给出。
