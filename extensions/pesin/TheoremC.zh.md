# Theorem C 与两个不同的振荡指数

[theoremC](PesinBridge/TheoremC.lean) 在与本工程 Theorem A 相同的假设下选取共同的谱隙和两边的部分熵。设 $a$ 为指定的正基底指数，$b<a$ 为最大垂直指数，$A$ 为最大基底指数，$k$ 为基底维数。若部分熵有正损失，则有一个常数 $\gamma\in[0,b]$。当 $\gamma>0$ 时，它几乎处处属于图上的垂直 Lyapunov 谱。对几乎每个中心都有

$$
\frac{\gamma}{A}\le\liminf_{r\downarrow0}\frac{\log\omega(x,r)}{\log r}
\le\limsup_{r\downarrow0}\frac{\log\omega(x,r)}{\log r}\le\frac{\gamma}{a}.
$$

当 $A=a$ 时得到极限。下盒维至少为 $k+1-\gamma/a$。截面 Hölder 连续或全部垂直指数为正时，$\gamma>0$。定理也给出了点态判据。若在正测度集上对数比的上极限大于 $b/a$，或各点有指数大于 $b/a$ 的局部幂次上界，则几乎处处整条快叶饱和。

## 临界值为什么属于垂直谱

1. 在 [CSelect](PesinBridge/CSelect.lean) 和 [CChoose](PesinBridge/CChoose.lean) 中，研究足够小的基底快叶片提升到图上之后的反向一致收缩率。用可数的速率和半径检验以及遍历性选取一个几乎处处相同的临界值。若达到共同谱隙内的快叶条件，就能用 Theorem A 的局部饱和判据排除正损失。
2. 最关键的是跨过只有基底指数的区间。取两端避开谱的 $0<s<t$，假设 $(s,t]$ 内没有垂直指数。若 $v\in E_F^{>s}$ 且 $D\pi\,v\in E_f^{>t}$，则 $v\in E_F^{>t}$。这是快空间投影的满射性和两个核相同的结果。中间可以有基底指数。
3. [pullback_fast_tube](PesinBridge/CFlag.lean) 把这条线性结论提升到局部叶。用 $P,Q$ 参数化总空间的 $s,t$ 快叶，$L$ 参数化基底的 $t$ 快叶，并取 $Q$ 的局部左逆 $e_Q$。在局部坐标中考虑
   $$(u,v)\longmapsto (e_Q(P(u)),\ \pi(P(u))-L(v)).$$
   上一步给出微分单射，故在中心附近单射。由此，足够小的 $s$ 快叶片中投影落在小 $t$ 快叶片内的点，已经属于总空间的 $t$ 快叶。若正临界值落在垂直谱外，就可以跨过它提高收缩率，得到矛盾。

## 内蕴球和振荡

[leafBall](PesinBridge/CLength.lean) 以定义在单位区间上、Lipschitz 常数严格小于半径的路径定义内蕴开球。路径必须在快叶拓扑中连续，速度用环境黎曼距离控制。[ae_leafBall_topology](PesinBridge/CLengthTopology.lean) 证明对典型中心这与在浸入参数中要求路径连续一致。这里没有额外证明这一距离与另一套分段光滑曲线积分 API 逐点相等。

[CLengthUpper](PesinBridge/CLengthUpper.lean) 用短路径与局部估计控制整个内蕴球，得到上界。[CGapsLower](PesinBridge/CGapsLower.lean) 从不能进一步提高的收缩率得到分离点，回到每个充分小尺度给出下界。[CResult](PesinBridge/CResult.lean) 将这两组幂次估计转成对数比的结论。注意 $\log r<0$，振荡下界给出的是对数比上界。

## §6 的具体例子

[two_graphs](PesinBridge/ExampleGraphs.lean) 取环面自同构 $P(x,y)=(2x+y,x+y)$、$\lambda=(3+\sqrt5)/2$ 和 $\psi(x,y)=\cos(2\pi x)$。任取 $1<c_1<c_2<\lambda$，垂直线性部分为 $\mathrm{diag}(c_1,c_2)$。分别沿两个坐标轴加上 $\psi$，得到两个 $\mathbb T^2\times\mathbb P^2(\mathbb R)$ 上的同胚。两条连续不变截面的像都落在仿射图的一块紧集内。[skew_rates](PesinBridge/ExampleProjectiveSkew.lean) 对斜积的实际迭代在仿射图中求垂直导数，两边的谱均为 $\{\log c_1,\log c_2\}$。

令 $E_t$ 表示沿 $(1,\lambda-2)/2$ 的平移，振荡在 $|t|<r$ 上用基底和仿射纤维的乘积距离计算。小尺度的基底距离恰为 $|t|/2$。对每个 $i$ 存在 $K_i,C_i>0$，对每个中心和 $0<r\le1$ 都有

$$K_i r^{\theta_i}\le\omega_i(x,r)\le C_i r^{\theta_i},\qquad
\theta_i=\frac{\log c_i}{\log\lambda}.$$

原点附近某条割线的斜率超过 $\pi/(\lambda-c_i)$。连续性使这一严格不等式在开集上成立。膨胀方向无理，沿该方向的平移从每一点出发都能进入这个开集，紧性给出统一的时间界。将割线反向拉回，用三角不等式在两个端点中选一个，就得到每个中心的振荡下界。[ExampleSeparation](PesinBridge/ExampleSeparation.lean) 进一步在每个小邻域找到一个固定伙伴，排除一切快于 $\log c_i$ 的反向指数跟踪。

这个直接证明不需要把例子代入 Theorem C。这里的入口处理上述矩阵和频率。[联合工程](../ly-graphs/Examples.zh.md) 给出一般整矩阵、非正交频率和整体光滑射影斜积的版本，并对[上述猫映射](../ly-graphs/CatEntropy.zh.md) 直接计算快熵与图测度的精确维数。
