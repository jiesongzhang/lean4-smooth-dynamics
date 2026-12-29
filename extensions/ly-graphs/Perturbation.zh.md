# 定理 D 的中间定理与几何条件

这里解释抽象扰动定理。三维环面的[完整入口](CenterGraphs.zh.md)已从整数矩阵和统一邻域构造下文的全部几何数据。

[扰动定理](TheoremDPerturbation.lean) · [曲面的定义](TheoremBBridge/VerticalBaseSurface.lean) · [正负两支的结论](TheoremDWindow.lean) · [夹角版](TheoremDAngle.lean)

## 1　量词的次序

入口为 `LedrappierYoung.Vertical.ProjectiveModel.theoremD_perturbation`。以下说明可直接对照它的参数。所有维数都是实维数。

先固定底流形 $M$、五维射影丛模型 $N$、平直覆盖 $p:W\to M$、等距标架 $Q$ 和可逆线性映射 $A$。这些静态数据由[环面模型](TheoremDFlatModel.lean)和[射影切丛](TheoremDProduct.lean)提供。$A$ 双向保持 $\ker p$，存在由单位特征向量组成的基 $b$，三个特征值满足 $|r_0|<1,\ r_1=1,\ 1<|r_2|$。基无需正交。

存在统一的 $\varepsilon>0$。对每个 $C^2$ 微分同胚 $f$，若

$$
\forall w\in W,\quad d(f(pw),p(Aw))<\varepsilon,\qquad
\forall x\in M,\quad\|Q_{fx}^{-1}D_xf\,Q_x-A\|<\varepsilon,
$$

则可以先选出三条连续不变线 $L_0,L_1,L_2$ 及两族连续强弧 $u,s$，再给定概率测度。每族弧都在统一正半径内为嵌入的单位速度 $C^1$ 弧，分别满足 $f^{-1}$、$f$ 的反向包含。[RateWindow](TheoremBBridge/SlopeWindowRates.lean) 给出沿线逐点的膨胀、收缩和支配关系，以及对任意概率测度的两个积分间隙。

对遍历概率 $\mu\ll\mathcal H^3$，若中心指数为正，则仅使用 $u$ 对应的局部曲面条件。中心指数为负时仅使用 $s$ 对应的条件。此处没有零中心指数的分形结论。

## 2　强弧如何成为结论

- [FlatDescent](TheoremBBridge/FlatDescent.lean) 用覆盖原点的局部逆和底空间连通性证明满射，再从保持核的线性映射构造商空间映射 $g$。若扰动位移的小提升为 $v$，则正反两提升分别为
  $$
  U(w)=Aw+v(pw),\qquad S(w)=A^{-1}(w-v(f^{-1}pw)).
  $$
  [FlatLifts](TheoremBBridge/FlatLifts.lean) 验证它们互逆并沿中心高度具有有界位移。
- [不变线构造](SlopeWindow.zh.md) 控制三条线与模型特征线的距离。邻域可按后续步骤所需的精度缩小。
- [覆盖空间上的强弧构造](SlopeUnstable.zh.md) 使用加权逆轨道和弧长重参数。不同提升给出的曲线投影相同。由 [ArcQuotient](TheoremBBridge/ArcQuotient.lean)，原点处局部单射给出所有弧共用的嵌入半径，局部连续截面给出联合连续性。[ArcReverse](TheoremBBridge/ArcReverse.lean) 只用正向导数接近，得到逆导数接近和反向所需的特征基重排。
- [ArcPair](TheoremBBridge/ArcPair.lean) 将上述构造与定理 D 的结论联立。较早的 [TheoremDIntegral](TheoremDIntegral.lean) 允许直接输入局部唯一可积的单位速度弧。当前扰动入口自行构造所需的两族弧。

## 3　中间定理使用的局部曲面

[HasBaseSurfaces](TheoremBBridge/VerticalBaseSurface.lean) 使用量词 `∃ᶠ x in ae μ`。等价地，具有所需局部对象的点集有正外测度。这里无需事先证明这组点可测。每个这样的点 $x$ 需要一个局部参数化 $\varphi:\mathbb R^2\to M$ 和曲线族 $\delta_p$，满足

1. $\varphi(0)=x$，$\varphi$ 在原点为 $C^1$ 浸入。
2. 记相应的强弧为 $\gamma$。对每个原点邻域 $S\subset\mathbb R^2$，当 $(p,t)$ 充分接近 $(0,0)$ 时，$\gamma(\varphi(p),t)$ 落在 $\varphi(S)$ 内。
3. 在原点附近，$\delta_p(0)=\varphi(p)$，曲线沿参数为 $C^2$，速度属于中心线，且 $\delta_0$ 在零点速度非零。记 $V(p,t)=Q_{\delta_p(t)}^{-1}\dot\delta_p(t)$，则 $\delta_p(t), V(p,t),\partial_tV(p,t)$ 在 $(0,0)$ 联合连续。对上述每个 $S$，$\delta_p(t)$ 在 $(p,t)$ 充分小时也落在 $\varphi(S)$ 内。

[Tangency](TheoremBBridge/VerticalTangency.lean) 和 [BaseSurface](TheoremBBridge/VerticalBaseSurface.lean) 从这些条件恢复切平面和提升。[后续几何推导](Vertical.zh.md) 将曲面写成局部图并推导收缩。[局部曲面](CUGeometry.zh.md)和[中心圆](CLCenter.zh.md)的构造将这里的条件化为对扰动邻域的要求。

## 4　角度与维数

`PositiveConclusion.angle` 和 `NegativeConclusion.angle` 对每个 $c<t<a$ 给出内在快叶球上的振荡指数。令 $d$ 为无向单位向量的弦长距离，$\theta=2\arcsin(d/2)$。[ArcAngle](TheoremBBridge/ArcAngle.lean) 证明 $d\le\theta\le\pi d/2$，且在实内积标架中 $\theta=\arccos|\langle v,w\rangle|$。[ArcOscCompare](TheoremBBridge/ArcOscCompare.lean) 将比较传递给上确界，[ArcLog](TheoremBBridge/ArcLog.lean) 说明对数比的极限不变。

取 $c=|\chi_c|$，正支 $a=\chi_u$，负支 $a=|\chi_s|$。对 $\phi(x)=(x,E_x^c)$ 和 $\nu=\phi_*\mu$，所得结论为

$$
\underline{\dim}_{\mathrm H}\nu>3,\qquad
\underline{\dim}_{\mathrm B}\phi(M)\ge 3+c/a,\qquad
\lim_{r\downarrow0}\frac{\log\operatorname{osc}_{x,t}(r)}{\log r}=1-c/a
$$

其中极限对几乎处处的 $x$ 成立。另有 $C^{2+\alpha}$ 时的精确维数公式

$$
\dim_{\mathrm H}\nu=3+\left(\frac1{a-c}-\frac1a\right)(a-h_*)\le3+\frac ca,
\qquad c\le h_*<a .
$$

[TheoremDIntrinsic](TheoremDIntrinsic.lean) 将 $h_*$ 确认为相应时间方向上全部 $a-c<t<a$ 的内在快叶熵。上界取等当且仅当 $h_*=c$。公式的对象是图测度，整个图集这里只给出下盒维数的下界。
