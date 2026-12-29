# 双向轨道估计与多速度乘积的维数公式

[有限乘积](TheoremBBridge/BowenProduct.lean) · [投影与因子映射](TheoremBBridge/BowenFactor.lean) · [移位实例](TheoremBBridge/BowenShift.lean) · [单系统几何条件](TheoremBBridge/BowenGeometry.lean)

## 多速度公式

令 $I$ 为有限指标集，$g_i$ 为紧度量空间 $Y_i$ 上的可测双射。令 $\mu$ 为乘积变换 $\prod_{i\in I}g_i$ 的任意遍历不变概率，乘积取最大度量。各边缘测度分别满足下文的双向轨道条件，正向速率为 $a_i>0$，反向速率为 $b_i>0$。坐标之间可以相关，允许重速率、零熵和奇异测度。

对 $S\subset I$，记 $\mu_S$ 为相应投影，$h(S)$ 为投影系统相对于 $\mu_S$ 的 Kolmogorov–Sinai 熵，取自然对数。证明中也推出这些熵都有限。对任意正速率族 $v$，定义

$$
S_{v,\le r}=\{i\in S:v_i\le r\},\qquad S_{v,<r}=\{i\in S:v_i<r\},
$$

$$
W_v(h,S)=\sum_{r\in v(S)}
\frac{h(S_{v,\le r})-h(S_{v,<r})}{r}.
$$

每个不同的速率只出现一次。正反两个方向分别按各自的速率排序。对每个 $S$，$\mu_S$ 都是精确维数测度，且

$$
\dim_H\mu_S=W_a(h,S)+W_b(h,S).
$$

这里的精确维数结论包含几乎处处的局部维数极限，以及上下两个测度 Hausdorff 维数与该值相等。取 $S=I$ 可直接使用 `InvariantGraphs.Bowen.Product.exact`。一般子族见 `Coordinates.subjoining_exact`。

例如两坐标满足 $a_1<a_2$、$b_2<b_1$ 时，正向先读第一坐标，反向先读第二坐标。记 $h_i=h(\{i\})$、$H=h(\{1,2\})$，则

$$
\dim_H\mu=
\frac{h_1}{a_1}+\frac{H-h_1}{a_2}
+\frac{h_2}{b_2}+\frac{H-h_2}{b_1}.
$$

## 因子增益与等号

从 $S$ 投影到 $D\subset S$，令 $k(U)=h(U\cap D)$。对 $v=a,b$ 分别令

$$
G_v=W_v(h,S)-W_v(k,S).
$$

[Comparison](TheoremBBridge/BowenFactor.lean) 给出 $G_a,G_b\ge 0$ 及

$$
\dim_H\mu_S=\dim_H\mu_D+G_a+G_b.
$$

两个维数相等，当且仅当对 $v=a,b$ 及每个 $r\in v(S)$ 都有

$$
h(S_{v,\le r})=h(S_{v,\le r}\cap D).
$$

只检验总熵覆盖的是最末一层。其余各层也会影响等号条件。[加权求和](TheoremBBridge/BowenGap.lean) 的证明只需各切层的熵差非负，无需熵差本身随切层单调。

* `Product.projection` 处理整个乘积投影到指定子族。
* `Coordinates.projection` 允许从任意子族继续投影。
* `Coordinates.Maps.compare` 处理两个具有相同速率列表的系统之间的逐坐标可测因子。要求总空间之间有保测半共轭，各坐标半共轭与总空间的因子映射交换。此时 $k$ 取下层各子族的实际 KS 熵。
* `Coordinates.exact` 和 `Coordinates.compare_images` 允许目标为一般度量空间。要求在一个满测度集上，像空间距离与选定子族的最大坐标距离双向相差有界倍数。原空间到像空间的映射无须单射。

## 每个边缘系统需要验证的轨道条件

设单个系统为 $(Y,g,m)$，取满测度集 $E$、尺度 $\varepsilon>0$ 和速率 $a,b>0$。称正数列 $r_n$ 的对数速率为 $-a$，是指 $n^{-1}\log r_n\to -a$。Lean 中只要求数列最终为正。[Bounds](TheoremBBridge/BowenGeometry.lean) 要求几乎每个中心 $x$ 满足以下两项，数列和开始成立的时刻均可依赖于中心。

1. 存在对数速率为 $-a$ 的 $r_n$，对所有充分大的 $n$，若 $y\in E$ 且 $d(x,y)<r_n$，则
   $$
   \max_{0\le j\le n}d(g^jx,g^jy)\,r_n\le d(x,y).
   $$
   对 $g^{-1}$ 另有同样的估计，使用速率 $-b$ 的数列。
2. 存在对数速率分别为 $-a,-b$ 的 $u_n,v_m$。对所有充分大的 $n,m$，若 $y\in E$ 且 $d(g^jx,g^jy)<\varepsilon$ 对 $-m\le j\le n$ 成立，则
   $$
   d(x,y)<\max\{u_n,v_m\}.
   $$

单系统的 `Bounds.exact` 给出 $h_m(g)/a+h_m(g)/b$。两个单系统的速率对相同时，`Bowen.factor_exact` 对保测可测半共轭给出 $\bigl(h_{\rm up}-h_{\rm base}\bigr)(1/a+1/b)$ 的维数增益。

### 验证这些估计的三个充分条件

[局部几何判据](TheoremBBridge/BowenUniform.lean) 都先要求正反一步在近点对上的 Lipschitz 常数分别至多为 $e^a,e^b$。

* `Bounds.of_uniform` 直接使用双向 Bowen 球的直径界 $C\max(e^{-an},e^{-bm})$。
* `Bounds.of_alternative` 要求每对充分接近的点在正向一步至少扩大 $e^a$ 倍，或在反向一步至少扩大 $e^b$ 倍。只要两点保持接近，已经选定的扩张方向就不能反转。
* `Bounds.of_product` 要求在尺度 $\delta$ 内整个过去保持接近的点对，反向距离小于 $Ce^{-an}$，整个未来保持接近时，正向距离小于 $Ce^{-bn}$。对于距离小于 $\varepsilon\le\delta/2$ 的 $x,y$，还需存在 $z$，使 $x,z$ 在整个过去、$y,z$ 在整个未来的距离均小于 $\delta/2$。无需选择连续或唯一的括号点。

[Bounds.power](TheoremBBridge/BowenPowers.lean) 证明紧空间同胚取正整数次幂时，轨道条件在适当缩小尺度后仍成立，两个速率均乘以幂次。应用维数公式时仍须验证所研究变换的遍历性。

## 证明与 NNIP 定理 B 的关系

先对每个坐标选择一个有限观测，使符号在正反轨道上的边界损失都是次指数的。取小于等于所有速率的共同常数 $c>0$。正向第 $i$ 个坐标读到 $\lfloor cn/a_i\rfloor$，反向读到 $\lfloor cn/b_i\rfloor$。各坐标的内外半径因此有相同对数速率 $-c$。

[混合名字](TheoremBBridge/BowenWeighted.lean) 按最快坐标整组删除做归纳，用条件信息增量计算每个方向的质量速率。[双向质量](TheoremBBridge/BowenJointRate.lean) 利用完整名字与给定过去时的质量速率相等，将两个方向相加。[度量比较](TheoremBBridge/BowenCoordinates.lean) 和[拉回球](TheoremBBridge/BowenPullback.lean) 把这个结果转为像测度的局部维数极限。[子族熵](TheoremBBridge/BowenJoining.lean) 再由名字分离性将有限观测的熵识别为各子系统的实际 KS 熵。

[单系统](TheoremBBridge/BowenDimension.lean) 的 `Bounds.profile` 直接构造一层 `FactorProfile`。若定理 B 的末层标签已经选定，[Bounds.coding_of_plaques](TheoremBBridge/BowenPlaques.lean) 对保持测度的同胚给出接入 `theoremB_rectangles` 的办法。要求每个末层标签的近点在相应半轨道上一致指数收缩，并且原子局部包含在同一方向始终足够接近的点。该要求可以只在满测度集上检验。多速度 joining 公式则直接计算所有切层的熵与维数增益。

这个判据覆盖能用上述坐标和轨道几何刻画的系统。一般非一致双曲测度的 Oseledets 分解不会自动给出这样的坐标因子或最大度量比较。因此它本身不证明一般光滑双曲系统总能满足这些条件。

## 无需额外几何输入的实例

[Shifts.exact 与 Shifts.projection](TheoremBBridge/BowenShift.lean) 处理任意有限个双边移位。第 $i$ 个坐标每步移动 $k_i\ge 1$ 格，各字母表有限，可以不同。每个双边移位取未来与严格过去两个流的二进前缀距离的最大值，外层再取最大度量。两个方向均有 $a_i=b_i=k_i\log 2$，因此任意遍历 joining 的精确维数为 $2W_a(h,I)$。这里只需指定步长并假定乘积变换下的遍历性，轨道估计和投影等号判据均已在 Lean 中证明。
