# 第 6 节　同一垂直谱如何选出不同的振荡指数

[总定理 fourier_examples](FourierExamples.lean) · [快叶分类](TheoremBBridge/FamilyFlags.lean) · [维数](TheoremBBridge/FamilyMeasure.lean) · [猫映射的熵公式](CatEntropy.zh.md)

设 $P\in\mathrm{GL}(2,\mathbb Z)$，$Pe=\lambda e$，$\lambda>1$。对任意 $k\in\mathbb Z^2$ 满足 $k\cdot e\ne0$，取 $\varphi(x)=\cos(2\pi k\cdot x)$ 及 $1<c_1<c_2<\lambda$。这里不需要 $P$ 对称。正文中的两个例子都在此范围内。

在 $\mathbb T^2\times\mathbb{RP}^2$ 的仿射部分令

$$
\begin{aligned}
F_i(x,w)&=(Px,\operatorname{diag}(c_1,c_2)w+e_i\varphi(x)),\\
u_i(x)&=-\sum_{n\ge0}c_i^{-n-1}\varphi(P^nx),\\
g_i(x)&=(x,e_i u_i(x)),\qquad \theta_i=\frac{\log c_i}{\log\lambda}.
\end{aligned}
$$

Lean 中两个坐标轴依次用 `false`、`true` 表示。底空间使用两个单位圆的最大值距离，射影平面使用[正交投影矩阵距离](TheoremBBridge/ExampleMetric.lean)。[光滑扩张](TheoremBBridge/FamilySystem.lean) 及其逆映射都定义在整个紧流形上。截面的像在一个紧仿射块中，两个系统沿截面的纤维迭代导数都给出 $\{\log c_1,\log c_2\}$。令 $m$ 为 Haar 概率，则每个 $\nu_i=(g_i)_*m$ 的支集是整张图 $\Gamma_i$，每个正次迭代都遍历。

## 逐点振荡与快叶

用 $v=e/(2k\cdot e)$ 参数化扩张直线，记 $x_t=x+tv$。沿过零点的直线，强迫项恰为 $\cos(\pi t)$。取 $t=\lambda^{-n}$，级数差每项同号，故

$$
u_i(\lambda^{-n}v)-u_i(0)\ge 2c_i^{-n-1}.
$$

[稠密性](TheoremBBridge/FamilyDense.lean) 和[一致振荡估计](TheoremBBridge/FamilyPower.lean) 将这个偏差传播到所有中心。存在 $K,C>0$，对每个 $x$ 与 $0<r\le1$ 都有

$$
Kr^{\theta_i}\le \sup_{|t|<r}d(g_i(x_t),g_i(x))\le Cr^{\theta_i}.
$$

参数速度固定，换成弧长只改变常数。[整体 Hölder 估计](TheoremBBridge/FamilyHolder.lean) 适用于任意两点。[逐点判据](TheoremBBridge/FamilyHolderSharp.lean) 给出每个中心的最优指数恰为 $\theta_i$，且端点成立。

固定 $0\le\tau<\log\lambda$。快叶的定义要求负向收缩率严格大于 $\tau$。底快叶[恰为整条扩张线](TheoremBBridge/FamilyBaseLeaf.lean)。在 $x_t$ 上方，以

$$
e_i\left(u_i(x)+\sum_{j\ge1}c_i^{j-1}
   (\varphi(P^{-j}x_t)-\varphi(P^{-j}x))\right)
$$

为原点，记竖直偏移为 $w$。[平移级数](TheoremBBridge/FamilySeries.lean) 在有界参数带上一致收敛。[完整快叶](TheoremBBridge/FamilyFlags.lean) 恰由满足下表的仿射点组成。

| 阈值 | 可用偏移 | 同一底点的提升 |
| --- | --- | --- |
| $0\le\tau<\log c_1$ | $w\in\mathbb R^2$ | 整个仿射平面 |
| $\log c_1\le\tau<\log c_2$ | $w_1=0$ | 一条仿射直线 |
| $\log c_2\le\tau<\log\lambda$ | $w=0$ | 唯一，由级数给出 |

因此投影为双射当且仅当 $\tau\ge\log c_2$。另一方面，$g_i$ 将底快叶映入上方快叶当且仅当 $\tau<\log c_i$。对每个中心，在任意短的扩张弧上，都有一个点同时见证所有 $\log c_i\le\tau<\log\lambda$ 下的失败。取 $\log c_2<\tau<\log\lambda$ 即得文中两个例子的非饱和性。

## 维数

[覆盖估计](TheoremBBridge/FamilyBox.lean) 给出 $N(\Gamma_i,r)\asymp r^{-(3-\theta_i)}$。上下盒维数都等于 $3-\theta_i$，第一张图的盒维数严格大于第二张。临界次幂 $3-\theta_i$ 下的 Hausdorff 测度有限。

[质量估计](TheoremBBridge/FamilyMeasure.lean) 还给出某个 $s_i>2$ 使 $\nu_i(\overline B(g_i(x),r))\le Cr^{s_i}$ 对所有中心和充分小的半径一致成立。于是对所有 $m(S)>0$ 的集合，

$$
2<\underline{\dim}_{\rm H}\nu_i\le\dim_{\rm H}g_i(S)
\le\dim_{\rm H}\Gamma_i\le 3-\theta_i.
$$

这一步有一个适用于一般度量空间的证明。[strict_gain](TheoremBBridge/ExampleGap.lean) 假定底空间二可数、带有限 Borel 测度，所有小球的测度统一与 $r^D$ 双边可比。可测映射 $g$ 满足 $d(x,y)\le d(gx,gy)\le C d(x,y)^\theta$，其中 $0<\theta<1$。若在每个充分小的尺度 $R$、每个中心 $x$，都存在 $d(x,y)\le R/2$ 且 $d(gx,gy)\ge KR^\theta$，则图测度的下 Hausdorff 维数严格超过 $D$。证明先在小球原像的加厚集附近[找到孔洞](TheoremBBridge/ExampleHoles.lean)，再对距离至多为 $R$ 的点对[交换积分顺序](TheoremBBridge/ExampleDrop.lean)，得到[固定比例的质量损失](TheoremBBridge/ExampleLoss.lean)。[迭代到停止尺度](TheoremBBridge/ExampleDropPower.lean) 得到严格的幂次增益。这里的映射已经包含底坐标。

[猫映射的进一步计算](CatEntropy.zh.md) 取 $P=\left(\begin{smallmatrix}2&1\\1&1\end{smallmatrix}\right)$、$k=(1,0)$，给出快熵和图测度的精确维数。一般 $P,k$ 使用上面的质量界。两个范围的结果均未确定整张图的 Hausdorff 维数是否达到盒维数。

## 任意球心处的密度与两张图的 Hausdorff 维数分离

固定一个 $i$。任取 $\beta>\theta_i$ 和 $M>0$，则存在 $s>2$、$C,\varepsilon>0$，使得对所有 $x\in\mathbb T^2$、$z\in\mathbb R$ 和 $0<r<\varepsilon$，

$$
m\{y\in \overline B(x,r):|u_i(y)-z|\le M r^\beta\}\le C r^s.
$$

[标量集中估计](FourierDensity.lean) 中的两个中心可在每个尺度任意选取。固定任意常数 $A$，对 $g=g_i$ 或 $g=u_i$ 都有

$$
\frac{m\{y\in\overline B(x,r):d(g(y),g(x))>A\,d(x,y)^\beta\}}
{m(\overline B(x,r))}\longrightarrow 1
$$

且收敛对 $x$ 一致。结合 $\theta_i$ 阶的整体 Hölder 上界可知，要求估计仅在密度为一的点集上成立，也无法提高指数。

[局部集中估计](TheoremBBridge/FamilyConcentration.lean) 的证明允许任意度量目标，只需底空间体积正则、映射具有 $\theta$ 阶上界和每个小球上的同阶振荡下界。先把窄带的原像截在半径 $r$ 的底球内。它的 $r$ 邻域质量至多为常数乘 $r^D$。每当 $Mr^\beta\le (K/8)R^\theta$，就能对这个交集应用一次[质量损失](TheoremBBridge/ExampleLoss.lean)。当 $\beta>\theta$ 时，可执行的次数随 $r$ 缩小而增加。[按两个尺度迭代](TheoremBBridge/ExampleDropPower.lean) 得到新的幂次 $s>D$，再[除以底球质量](TheoremBBridge/FamilyUniform.lean) 即得一致极限。

另有一个[维数分离结论](FourierSeparation.lean)。固定 $1<c_1<\lambda$。当 $c_2$ 从下方充分接近 $\lambda$ 时，对每个 $m(S)>0$ 的集合同时有

$$
\dim_{\rm H}\Gamma_2
<\underline{\dim}_{\rm H}\nu_1
\le\dim_{\rm H} g_1(S).
$$

这是因为第一张图和 $\nu_1$ 与 $c_2$ 无关，而第二张图的上界 $3-\theta_2$ 趋向 $2$。两个斜积仍有相同的垂直谱。此论证没有断言任意 $c_1<c_2$ 都有严格的 Hausdorff 维数排序。
