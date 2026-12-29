# NNIP 定理 B 的双向编码判据

[主定理](TheoremBRectangles.lean) · [中心图](CenterRectangles.lean) · [双边移位](TheoremBBridge/ShiftDimension.lean) · [验证记录](verification/flags.txt)

## 定理 B 还需要什么

[原来的精确等式](TheoremB.lean)要求分别给出两个空间上稳定与不稳定条件维数之和等于环境局部维数。现在 `theoremB_rectangles` 从各自的有限编码和两个方向的 `FactorFlag` 推出这些等式，同时得到两个测度的精确维数和

$$
\dim_H\nu=\dim_H\mu+G^++G^-.
$$

只要求上层遍历。底空间的遍历性由因子映射推出。两个空间可用不同字母表和尺度。某个方向没有正指数时，末层取点分割，条件维数为零。允许零指数的下界仍由 `theoremB` 直接给出，无需下面的编码。

## 几何条件

记单个系统为 $(X,T,\lambda)$，两个末层分割为 $A,B$。取一个有限可测观测 $p$，选定满测度集 $S$。要求在几乎每个中心的某个邻域内，$A$ 和 $B$ 的原子限制到 $S$ 后，分别与整个过去、整个未来的名字原子相同。两种名字都包括时刻零。

对每个 $n$，让 $U_n$ 只读 $0,\ldots,n$ 的名字，$V_n$ 只读 $0,\ldots,-n$ 的名字。可以合并任意多个名字，也可以让不同坐标读到不同的时刻。写 $R_n(x)=U_n(x)\cap V_n(x)$，这里用观测在 $x$ 处的原子表示相应集合。[Coding](TheoremBRectangles.lean) 要求存在 $c>0$，使得几乎每个 $x$ 都有两列半径满足

$$
\frac{\log r_n}{n},\ \frac{\log s_n}{n}\longrightarrow -c,\qquad
B(x,r_n)\cap S\subset R_n(x),\quad
R_n(x)\cap S\subset B(x,s_n)
$$

其中两个包含关系只须对充分大的 $n$ 成立。半径和起始时刻可以依赖于 $x$。

本判据仍要求上述编码。另一路证明 [TheoremBExact](TheoremBExact.lean) 已在紧黎曼流形上对导数局部 Hölder 的微分同胚和双曲遍历概率证明了所需的环境维数相加。它分别选取两种观测，利用[双向计数和横截估计](Counting.zh.md)绕过构造共同编码的问题。

## 联合质量的指数为何相加

1. [WordRate](TheoremBBridge/WordRate.lean) 证明完整正向名字的无条件质量和给定整个过去的条件质量有相同的对数速率。两者都等于观测熵的相反数。反向同理。
2. [BlockProduct](TheoremBBridge/BlockProduct.lean) 中的 `forget` 处理粗化。令 $P$ 为完整名字，$D$ 为其粗化，$A$ 为完整过去，$C_n$ 为过去的一部分。以 $p_A(D)$ 表示所观测原子在给定 $A$ 后的概率，令 $K_n=(n+1)^2$。在几乎每个样本上，对充分大的 $n$ 有

   $$
   p(P)p_A(D)\le K_n^2 p_A(P)p_{C_n}(D),\qquad
   p_{C_n}(D)\le K_n p_A(D).
   $$

   第一个估计来自对给定 $D$ 后剩余名字的似然比较、条件概率链式法则以及对 $D$ 本身的比较。由第一步，$p(P)$ 和 $p_A(P)$ 的对数之差为 $o(n)$。所以只要 $p_A(D)$ 有速率，换成 $p_{C_n}(D)$ 就保留这一速率。
3. [Rectangles](TheoremBBridge/Rectangles.lean) 中的 `half_rate` 用到一个事实。在固定过去的原子内，$V_n$ 已经确定。因此 $R_n$ 和 $U_n$ 的条件质量相同，由球的包含关系，其对数速率为 $-c\delta^u$。同理，给定未来时 $V_n$ 的对数速率为 $-c\delta^s$。
4. 对 $U_n$ 忘掉全部过去，对 $V_n$ 只保留 $U_n$。于是由链式法则，$\lambda(R_n(x))$ 的对数速率为 $-c(\delta^u+\delta^s)$。再用球的两侧包含和质量的单调性，得到所有半径下的局部维数极限。整个推导允许过去和未来相关。

[LocalTrace](TheoremBBridge/LocalTrace.lean) 通过两个分割的公共细分证明局部一致的原子给出局部成比例的条件质量。[DiagonalDimension](TheoremBBridge/DiagonalDimension.lean) 用可数尺度和解积分把几乎每个条件测度下几乎处处的维数结论移到条件中心。

## 投影、中心图和可检验的例子

* [FastProjection](TheoremBBridge/FastProjection.lean) 在共同阈值下只要求上层原子局部包含于快叶、底层原子包含相应的加权逆向轨道邻域。两个条件均可限制在满测度集上。Lipschitz 半共轭将上层快叶送到底层快叶。利用可数个尾部界和条件测度的支撑，推出投影标签的条件概率为正。由 `FactorFlag.ofFastProfiles` 可组合两套独立给出的熵和维数数据。
* [CenterRectangles](CenterRectangles.lean) 从一个底空间熵值、图截面和时间反演推出两个方向的总熵。若底空间逆映射的 Lipschitz 常数至多为 $e^t$，且第一反向原子中的典型点同属阈值 $t$ 的严格快叶，则其投影相同。截面再给出图上原子的单点性。正向第二级的熵上界来自共同阈值的投影比较。仍需验证两套旗标、相邻维数增量的两个秩界、编码和严格维数增益等输入。
* [ShiftDimension](TheoremBBridge/ShiftDimension.lean) 直接将完整双向名字与二进前缀度量的球比较。对有限字母双边移位上的任意遍历不变概率，精确维数为 $2h/\log 2$。对这类移位间的保测半共轭，维数增益为 $2(h_{\rm up}-h_{\rm base})/\log 2$，维数相等当且仅当熵相等。这里无需提供旗标、条件维数或独立性假设。

## 两个独立的几何判据

[Bowen 轨道判据](TheoremBBridge/BowenDimension.lean) 允许每个方向各有一个速率 $a,b>0$。正、反方向有相应的轨道内球估计，且有限双向轨道球具有匹配的直径估计时，任意遍历概率的精确维数为 $h/a+h/b$。两个系统的速率相同时，保测可测因子给出维数差 $(h_1-h_2)(1/a+1/b)$。在[局部乘积版本](TheoremBBridge/BowenUniform.lean)中，括号点只需存在，不要求唯一或连续。局部扩张上界和半轨道收缩率须匹配。

[横截性判据](TheoremBBridge/CountingDimension.lean) 使用另一种几何条件。在每个可测块内取同指数速率的半径 $r_n,s_n$。若两个 $r_n$ 球内各有一个点提供相同的长未来名字，又各有一个点提供相同的长过去名字，则两个球心的距离小于 $s_n$。同一球内的两个见证点可以不同。允许可数个块覆盖几乎处处，块上的观测也可以不同。

证明对球内出现的所有名字求边缘概率总和。按目标名字分布与样本名字分布的概率比加权，对看见同一名字的所有球心积分，再用 Fubini 定理交换积分顺序。由横截性，相应的中心只能落在一个受控的球内。分别固定整个过去或未来，先得到两种边缘总和的指数。再以两个边缘分布的乘积作比较，得到环境球的指数。原测度允许相关性。独立的 [CrossWord](TheoremBBridge/CrossWord.lean) 引理允许用另一个有限观测的全部过去作条件而不改变未来名字的质量指数。
