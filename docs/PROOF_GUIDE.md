# 证明路线与物理语义

这份导读解释哪些数学步骤封闭了旧接口；它不替代 Lean 证明。原稿中的全部编号、对应文件和声明名见[逐项索引](CLAIM_MAP.md)。证明体可以走等价路线。上游文件中的注释若称某项结果仍为外部输入，反映的是这些保留文件各自的接口，最终用法以 `EC2.Closed` 为准。

## 1. 先检查定理谈的是哪些对象

* **态。** `MState` 以有限指标集上的复 Hermitian 矩阵、半正定性和迹一为数据。`Closed.density_iff` 同时证明反方向，即任意满足上述条件的复矩阵都在量化范围内。`Q = Fin 2`；任意正有限维数都可取 `Fin d`。`Fintype`、`DecidableEq` 供有限求和与矩阵计算使用；`Nonempty` 排除没有迹一态的零维 Hilbert 空间。没有约束辅助空间彼此等维。
* **张量与边缘。** 输入索引为 $(A\times A')\times(B\times B')$；`physical_AB`、`physical_aux` 展开为逐项沿被迹掉指标求和，`physical_product` 展开为两矩阵元之积。纯态向量归一，外积为密度矩阵；系数矩阵 $M$ 的 Alice 边缘为 $MM^\dagger$。这里的偏迹不做额外除维数操作。
* **熵与凸屋顶。** `von_neumann_bits` 为 $\sum_i -\lambda_i\ln\lambda_i/\ln 2$，约定 $0\ln0=0$。`formation_inf` 在实数序中给出下确界的两个方向：每个有限纯态分解的平均边缘熵都是上界；任一下界都不大于此值。标签大小没有预设上界。纯态相位无关，零概率标签可任取单位向量，不对零向量做除法。`concurrence` 是纯态 $2|\det M|$ 的凸屋顶。它和 `formationBits` 分别定义，Wootters 等式才把它们联系起来。
* **读谱。** `physicalFlip` 对计算基元素逐项复共轭，并左右乘 $J=\sigma_y\otimes\sigma_y$。`ordered_wootters` 首先证明一般非 Hermitian 矩阵 $\rho\widetilde\rho$ 的特征多项式恰为 $\prod_{i=1}^4(X-d_i^2)$，其中 $d_i$ 非负降序。`orderedRoots_eq`、`roots_unique` 把它与实际特征根的带重数列表对应起来。因此从根的实部开方没有丢掉虚部、零根或重根。`spectral_readback` 给出仅以 $\rho$ 为输入的 concurrence、形成纠缠、最小可达速率和成本公式。

直接参阅 [Semantics](../EC2/Semantics.lean)、[BlochReadback](../EC2/BlochReadback.lean)、[SpectralReadback](../EC2/SpectralReadback.lean) 和[物理定义实录](../evidence/accepted/Definitions.log)。

## 2. 复矩形 Schatten–Hanner，所有实数 $q\ge 2$

旧接口 `Literature.ComplexRectangularHanner` 由 [HRect](../EC2/HRect.lean) 的 `complex_rectangular_hanner` 提供。只证有限维矩阵所需的结论。构造借鉴 [Heinävaara 的正测度思路](https://arxiv.org/abs/2310.03227)与 [Chen 的加倍矩阵铅笔](https://hexagonmath.org/2611.01228v1)；本包在 Lean 中直接处理行列式、实直线积分、极限和矩，不调用一般 von Neumann 代数中的结论。

**标量支撑式。** 对 $a,b>0$，选 $u,v\ge0$ 使
$$
 |x+y|^q+|x-y|^q \le u|x|^q+v|y|^q,\qquad x,y\in\mathbb R,
$$
且在 $(a,b)$ 取等。[HScalar](../EC2/HScalar.lean) 在 $t>0$ 上将 $(a+t)^q+|a-t|^q$ 对 $t$ 的导数除以 $qt^{q-1}$，得到关于 $a/t$ 的非减函数。在 $t=b$ 取相应斜率 $v$，由导数符号证明减去 $vt^q$ 后的函数在该点取最大值。齐次性与端点分析给出全平面不等式，包含 $q=2$。

**正密度。** 先设 $A,B$ 为 Hermitian 且每个非零实系数组合可逆。记
$$
 P(F)=\ln|\det(I-F)|,\qquad
 L(D,F)=\int_{\mathbb R} \left[P(F+tD)+P(F-tD)-P(tD)-P(-tD)\right]dt .
$$
这里 $D$ 可逆且 Hermitian。沿每条线只有有限个多项式零点，不影响积分。沿 $t$ 因式分解后，用到
$$
  G_z(t)=\ln|t-z|+\ln|t+z|-2\ln |t|,\qquad
  j_z(t)=\frac{\ln|t-z|-\ln|t+z|}{t}.
$$
实根的 $G_z$ 积分为零；复根的积分是一非负常数乘 $|\operatorname{Im}z|$。证明还给出 $\int|G_z|\le C|z|$，而 $\int |j_z|$ 有与 $z$ 无关的上界。实非零根的 $\int j_z=-\kappa\operatorname{sgn} z$，$\kappa>0$。关键可积性与支配收敛见 [HSecond](../EC2/HSecond.lean)、[HFirst](../EC2/HFirst.lean)、[HKernels](../EC2/HKernels.lean)。参考项 $F=0$ 的根全实，故 $L\ge0$。平移 $F\mapsto F+rD$ 只移动根的实部；$D\mapsto cD$ 则把积分乘 $1/|c|$（$c\ne0$）。

令 $L_\pm(D,F)=L(D,F)+L(D,-F)$，在 $\alpha\ne0$ 定义
$$
 I_{A,B}(\alpha,\beta)=L_\pm(\alpha B-\beta A,A/\alpha).
$$
在 $\alpha=0$ 处置零。该非负密度在交换和剪切坐标下协变，因而可用同一密度处理 $A,B,A+B,A-B$ 四个方向。[HPlane](../EC2/HPlane.lean) 的第一轴投影是
$$
 \int_{\mathbb R} I_{A,B}(\alpha,\beta)\,d\beta
   =4\kappa\sum_i \max\!\left( |\alpha|^{-1}-|\lambda_i(A)|^{-1},0\right).
$$

**投影的关键步骤。** 将直线方向改写成 $cA+B$，先仅在 $-R\le c\le R$ 积分。对固定 $t\ne0$ 在有限区间上平移变量，内部项抵消，留下两端点的差，涉及 $\int [P(F+tD)-P(F-tD)]/t\,dt$。以根的统一界和上述绝对可积估计分别处理换序。$R\to\infty$ 时用紧性选取根列子列，因式分解连续地传到极限；在 $I\pm uA$ 可逆时，极限根是非零实数，$\int j_z$ 的极限给出阶跃函数。排除的 $u$ 仅有限个，支配收敛并对 $0\le u\le |\alpha|^{-1}$ 积分得到上式。见 [HFubini](../EC2/HFubini.lean)、[HStrip](../EC2/HStrip.lean)、[HLimit](../EC2/HLimit.lean)、[HProjection](../EC2/HProjection.lean)。

**取矩并去掉正则性。** 积分 $\iint|\alpha|^q I_{A,B}$ 等于 $C_q\sum_i|\lambda_i(A)|^q$，其中
$$
 C_q=4\kappa\int_{\mathbb R}|x|^{q-1}\max(1-|x|,0)\,dx\in(0,\infty).
$$
令标量支撑式的 $a,b$ 分别为两矩阵的 Schatten 范数，积分后约掉 $C_q$，得到正则对上的结论。对一般自伴对，用
$$
 A_t=\begin{pmatrix}A&tI\\tI&0\end{pmatrix},\qquad
 B_t=\begin{pmatrix}B&itI\\-itI&0\end{pmatrix}.
$$
当 $t\ne0$ 时写出非零实组合的逆，$t\to0$ 时用连续函数演算取极限。最后将复矩形矩阵 $X$ 送到自伴扩张 $\begin{pmatrix}0&X\\X^\dagger&0\end{pmatrix}$，其平方为两个 Gram 块，$q$ 阶矩恰好加倍。零维情形单独处理。见 [HMoments](../EC2/HMoments.lean)、[HRegular](../EC2/HRegular.lean)、[HExtension](../EC2/HExtension.lean)、[HRect](../EC2/HRect.lean)。

**从 (6) 到 (5)、(12)。** [BlockExact](../EC2/BlockExact.lean) 与 [BlockGeneral](../EC2/BlockGeneral.lean) 作用于实际矩阵。对角、反对角拆分后，变号不改奇异值；在 $q=2$ 等号点比较右导数，包括两个范数重合时绝对值幂的零导数。直和熵给出一般校正项 $H(p_{00},p_{01},p_{10},p_{11})-h_2(x)-1$；平衡时其值为零。零矩阵不取对数范数导数，零权端点另证等号。

## 3. 两条 Wootters 公式

参见 [Wootters 原论文](https://arxiv.org/abs/quant-ph/9709029)。本包把凸屋顶定义、谱表达和可达系综分开处理。

1. 把任意纯态分解写成复矩阵 $Z$ 的列（已乘 $\sqrt{p_i}$），则 $\rho=ZZ^\dagger$；$S=Z^TJZ$ 复对称，平均纯态 concurrence 恰为 $\sum_i |S_{ii}|$。[WTakagi](../EC2/WTakagi.lean) 在酉群上极大化 $\sum_i w_i\operatorname{Re}(U^TSU)_{ii}$，其中正权重严格递减。列相位、列交换与两坐标酉旋转分别保证极大点处对角元非负、降序及非对角元为零。
2. [WSpectrum](../EC2/WSpectrum.lean) 通过 $AB$、$BA$ 的特征多项式关系把 Takagi 数同 $\sqrt{\sqrt\rho\,\widetilde\rho\,\sqrt\rho}$ 的谱联系起来；矩形 $Z$ 只引入额外零值。对任意系综，逆变换后按行使用三角不等式，得到 $\sum_i |S_{ii}|\ge\max(0,2d_1-\sum_jd_j)$，见 [WLower](../EC2/WLower.lean)。
3. 从 $Z=\sqrt\rho$ 及四维 Takagi 分解构造取等系综。若 $2d_1\le\sum d_j$，选相位组成闭合四边形，再用每个元素平方均为 $1/4$ 的实 Walsh 矩阵令对角全零。否则用列相位 $(1,i,i,i)$ 得到有符号对角 $(d_1,-d_2,-d_3,-d_4)$，记其和为 $c$。从这个对角矩阵减去 $c\operatorname{Re}(Z^\dagger Z)$（这里 $Z$ 已完成上述列变换），所得实矩阵迹为零。取实正交变换使其对角全零：在正交群上极小化对角平方和，两坐标旋转可将任意不相等的一对替换为均值，故极小点的对角全相等，迹为零迫使它们都为零。由此每个非零权列归一后的 concurrence 都是同一个 $c$。零权列不影响任何平均。见 [WPolygon](../EC2/WPolygon.lean)、[WHollow](../EC2/WHollow.lean)、[WEqualize](../EC2/WEqualize.lean)。
4. 双量子比特纯态的二阶边缘由迹与行列式定出两个特征值，给出熵 $W(C)$。在 $[0,1]$ 上证明 $W$ 凸且单调，Jensen 给出混态下界，共同 concurrence 系综给出上界。见 [WScalar](../EC2/WScalar.lean)、[WPure](../EC2/WPure.lean)、[Wootters](../EC2/Wootters.lean)。整个过程中没有把形成纠缠定义成 $W(C)$。

## 4. 固定轴与强超可加性

* **固定的是任意给定的允许轴。** 局域 Bloch 向量为零时，任意单位向量均可；两侧的选择独立。由真实 Pauli 迹先得到上游的局域酉协变。本版补全逆向的 [Bloch 矩阵重构](../EC2/BlochReadback.lean)，保留复矩阵元。
* **低秩与切片。** 秩至多二时核含乘积向量，搬到指定计算基向量，做列酉变换及局域相位规约。主证明仅需列系综上界。另证 [标准形 (14)](../EC2/CanonicalForm.lean)、[精确的 (15)、(20)](../EC2/CanonicalExact.lean)，包括 $C=2Lt/N$。高秩时在固定轴切片内作支撑扰动：实维数 $q^2\ge9$，若两个反对角元不同时为零，至多八个齐次约束；因此极点只余秩至多二或零面。零面既有显式零行列式系综，也给出[实对称矩阵的谱界 (22)](../EC2/RealRoot.lean)。
* **有限凸组合。** 上游证明采用极点凸包的闭包加连续性。本版另证[不加闭包的有限分解](../EC2/ExtremeReadback.lean)。在有限维实赋范空间中，把通过 $x$ 且 $x$ 位于内部的弦方向连同零向量组成一个子空间。若 $x$ 不是极点，就将非平凡弦向两侧延到最远端点。每个端点的双向可行方向均能按凸组合传回 $x$，但原弦方向在端点上已不能双向延伸，故维数严格下降。归纳得到有限极点凸组合，再在真实固定切片上给出两步 Jensen 链。
* **从测量到纯态。** 最大横向相关可达、可反号取非负，故存在 $\kappa\ge C$。在相应局域自旋本征基中，两边单点分布都均匀，四块权重为 $(1+\kappa,1-\kappa,1-\kappa,1+\kappa)/4$。同一对基给出 [式 (23)、(24)](../EC2/MeasurementExact.lean)。归一化非零块给出辅助边缘的纯态系综；其平均熵下界是辅助边缘的形成纠缠，于是得到 (25)。
* **任意混态和伙伴。** 对每个纯态分解逐项使用 (25)，再用两边缘上的凸性并对所有系综取下确界。不需跨系综共用一对轴。乘积态代入 (1) 给出下界，任意接近最优的两个系综的乘积给出反向不等式。归纳得每个正整数的等式，不只渐近极限。

## 5. 直接证明操作成本，不预设正则化

[Hayden–Horodecki–Terhal](https://arxiv.org/abs/quant-ph/0008134) 的一般定理适用范围更大。这里在原稿所需的双量子比特输入范围，借助已得的强超可加性直接证明操作成本的上、下界，再恢复旧的正则化接口。文献不作为 Lean 前提。

**资源与协议。** 将 $k$ 对普通 Bell 态的两侧局域指标分别合并，证明它等于 Schmidt 维数 $2^k$ 的最大纠缠态；$k=0$ 为一维态。`FiniteLOCC` 的节点是恒等或一侧的完整局域 Kraus 操作，结果索引决定后续子树，两侧局域维数可以变化。作用在未归一化分支上，最后求和。逐节点证实正性和总迹守恒，分支不作后选择。每个块长只要求一棵有限树，序列没有统一轮数限制。见 [定义](../EC2/ConsequencesLOCC.lean)、[守恒](../EC2/ConsequencesLOCCSoundness.lean)和 [Bell 资源等式](../EC2/ARank.lean)。

**下界。** 由树归纳，输出有一个每项系数矩阵秩至多 $2^k$ 的纯态分解。归一化非零列，使用秩熵上界，得到 $E_F(Y)\le k$。固定任意 $r<E_F(\rho)$，只在单个双量子比特空间上使用连续性，取足够小的迹距离阈值 $\delta>0$。若 $Y$ 与 $\rho^{\otimes N}$ 的距离小于 $\delta$，每个单份边缘也如此。将 (1) 逐份剥离，得 $Nr\le E_F(Y)$。因此所有 $N\ge1$ 同时满足 $k/N\ge r$。取极限，再令 $r$ 趋于 $E_F(\rho)$ 得到速率下界。见 [ARankEntropy](../EC2/ARankEntropy.lean)、[AConverse](../EC2/AConverse.lean)。不需要假设指数增长维数上的统一连续性。

**可制备性。** 在需要的输出维数 $a\ge D=2^k$ 下，对每个秩不超过 $D$ 的未归一化列态系数矩阵，作奇异值分解并补齐零列，写成 $Z_i=A_i B_i^T$，$B_i^\dagger B_i=I_D$。归一化总质量给出 $\sum_i\|A_i\|_2^2=1$。Alice 的结果包含标签 $i$、循环移位和所有列符号；符号平均消去非对角项，移位和把对角项化为迹，保证完备。Bob 依结果作相应等距映射；分支求和恰给出预期混合态。见 [APrepare](../EC2/APrepare.lean)、[AFactor](../EC2/AFactor.lean)。

**渐近上界。** 取 $E_F(\rho)<R\le1$，选平均自然熵 $c<R\ln2$ 的有限系综。按标签概率与相应纯态的 Schmidt 概率联合取样，记给定标签的 Schmidt 概率为 $p$，取信息量 $-\ln p$ 的中心二阶矩 $V$。$N$ 重乘积系综的均值和中心二阶矩分别为 $Nc,NV$。令 $k=\lceil RN\rceil$，保留 $2^k p\ge1$ 的谱分量，至多 $2^k$ 项。若丢弃质量为 $\delta$，归一化保留分量后的迹距离不超过 $\sqrt{2\delta}$；全丢弃时用乘积态。平均后用二阶矩界得到可实现误差
$$
 T(Y,\rho^{\otimes N})\ \le\
 \sqrt{\frac{2V}{N(R\ln2-c)^2}}.
$$
这同时处理零概率与取整。速率 $1$ 有精确协议；沿收缩容差取对角序列，最优值本身也可达。见 [ATruncate](../EC2/ATruncate.lean)、[AVariance](../EC2/AVariance.lean)、[ADirect](../EC2/ADirect.lean)、[Rate](../EC2/Rate.lean)。

**误差与正则化。** 记根保真度 $F=\|\sqrt\rho\sqrt\sigma\|_1$，迹距离 $T=\|\rho-\sigma\|_1/2$，在任意有限维数证明
$$
  1-F\le T\le\sqrt{1-F^2}.
$$
因此通常的 $\sqrt{2-2F}$ 和 HHT 的 $D=2\sqrt{1-F}$ 都与迹距离有相同的趋零判据，含维数随块长变化的情形。HHT 式 (25) 的两端分别是 $D^2/4$ 与 $\sqrt{D^2/2-D^4/16}$；见 [FFuchs](../EC2/FFuchs.lean) 与 [HHMetric](../EC2/HHMetric.lean)，对应原稿所引 [Fuchs–van de Graaf](https://doi.org/10.1109/18.761271)。对每一固定块长取有限协议输出的迹距离闭包也不改变可达速率；两种集合的双容差单块判据给出相同最小值，见 [OperationalLimits](../EC2/OperationalLimits.lean)。这些变体沿用本稿普通 Bell 对约定。最后将直接得到的操作成本与精确张量幂形成纠缠的极限比较，得到 [旧 HHT 接口所需的全部结论](../EC2/ACost.lean)。

这里没有把协议类替换成任意可分操作、放宽成后选择或预置催化资源，也不主张同样的证明给出任意维数输入下的 HHT 一般定理。
