# 原文与 Lean 声明逐项对应

依据 `manuscript/EC2_PROOF.tex`（共 446 行；无附录）。以下范围均为该文件的行号，不是 PDF 页号。每个声明链接给出 Lean 源文件与起始行；若本地阅读器不支持锚点，用 [索引](DECLARATIONS.tsv) 查文件、行号、完整命名空间。声明的完整类型见 [声明实录](../evidence/accepted/Statements.log)、[显式参数实录](../evidence/accepted/Explicit.log)、[按名称筛选的简明类型](../evidence/accepted/AllPublicTypes.log)、[所有定理常量的完整显式类型](../evidence/all-theorems/AllKernelTypes.log)。

[手写物理目标类型](../scripts/PhysicalContracts.lean)与重点声明直接做类型比对。尤其可核对其中的式 (4)：表达式使用实际可达速率的下确界，没有用形成纠缠的正则化来定义操作成本。

**如何读表。** “闭合”指在原命题的对象和条件下已给出证明，不要求用户提供 Hanner、Wootters 或正则化定理。输入态、维数、矩阵归一、给定边缘轴等原有条件仍保留。章节内的通用变换引理会有其本来应有的前提，例如导数、Gram 分解或支撑条件；这里同时指出实际调用中如何取得这些前提。行文中的代数改写可以在同一个证明体内，不把每次改写都计作一条独立研究结论。

## 1. 定义、主定理、两条引理

| TeX 行 / 编号 | 语义边界与结论 | 实际声明 |
|---|---|---|
| 72–78，态与熵 | 闭合。态与 PSD 且迹一的复矩阵双向对应；自然熵除以 ln 2。对任意有限纯态系综的真实下确界给出 IsGLB，不要求最优解存在。 | [`EC2.Closed.density_iff`](../EC2/Semantics.lean#L19)<br>[`EC2.Closed.von_neumann_bits`](../EC2/Semantics.lean#L30)<br>[`EC2.Closed.formation_inf`](../EC2/Semantics.lean#L34) |
| 72–78，局域系统 | 闭合。分别按同一对辅助指标、同一对量子比特指标求偏迹，乘积按 AA′:BB′ 重排。 | [`EC2.Closed.physical_AB`](../EC2/Semantics.lean#L51)<br>[`EC2.Closed.physical_aux`](../EC2/Semantics.lean#L55)<br>[`EC2.Closed.physical_product`](../EC2/Semantics.lean#L59) |
| 80–84，W | 闭合。定义域 [0,1]，二进熵，端点 0 和 1；严格递增。 | [`EC2.Entropy.wBits_zero`](../EC2/EntropyScalar.lean#L151)<br>[`EC2.Entropy.wBits_one`](../EC2/EntropyScalar.lean#L152)<br>[`EC2.Closed.wBits_strict`](../EC2/Semantics.lean#L77) |
| 86–95，Wootters | 闭合。σᵧ⊗σᵧ、逐项复共轭、ρρ̃ 的特征多项式（含重数）与非负降序平方根；纯态行列式 concurrence 的凸屋顶。按真实特征根排序，证明根列表唯一，并给出成本的直接谱读数。 | [`EC2.Closed.pauli_y_pair`](../EC2/Semantics.lean#L64)<br>[`EC2.concurrence_pure`](../EC2/ConcurrenceQuantum.lean#L52)<br>[`EC2.ordered_wootters`](../EC2/WOrdered.lean#L26)<br>[`EC2.Closed.orderedRoots_eq`](../EC2/SpectralReadback.lean#L19)<br>[`EC2.Closed.roots_unique`](../EC2/SpectralReadback.lean#L39)<br>[`EC2.Closed.spectral_readback`](../EC2/SpectralReadback.lean#L50)<br>[`EC2.wootters_spectral`](../EC2/Wootters.lean#L13)<br>[`EC2.wootters_formation`](../EC2/Wootters.lean#L37) |
| 97–101，(1) | 闭合。Ω 任意混态；A,B 为二维；A′,B′ 独立任意非空有限指标类型，不限秩或支撑。 | [`EC2.Closed.strong_superadditivity`](../EC2/ClosedCore.lean#L69) |
| 103–107，(2) | 闭合。ρ 任意双量子比特；σ 为任意有限维双体态；是等式。 | [`EC2.Closed.arbitrary_partner_additivity`](../EC2/ClosedCore.lean#L74) |
| 109–113，(3) | 闭合。对所有自然数 n 且 n>0 给出 n·W(C(ρ))，非仅极限。 | [`EC2.Closed.formation_tensor_power`](../EC2/ClosedCore.lean#L83) |
| 115–123，(4) | 闭合。操作性稀释成本为可达速率集的扩展非负实数下确界；另证有限及实数公式，避免 toReal(∞) 歧义。 | [`EC2.Closed.entanglement_cost_formula`](../EC2/Closed.lean#L11)<br>[`EC2.Closed.entanglement_cost_finite`](../EC2/Closed.lean#L15)<br>[`EC2.Closed.entanglement_cost_real_formula`](../EC2/Closed.lean#L19) |
| 127–140，引理 1，(5) | 闭合。任意复矩形四块、总 Frobenius 范数平方 1、(x,y,y,x)/2 权重。零块按零贡献处理。 | [`EC2.Closed.balanced_block_entropy`](../EC2/ClosedCore.lean#L23)<br>[`EC2.weightedBlockEntropy_of_zero_weight`](../EC2/Quantum.lean#L101) |
| 227–244，引理 2，(13) | 闭合。对每个边缘允许的单位轴对（零 Bloch 向量时任取）；上确界确实是达到的最大值。 | [`EC2.Closed.fixed_axis_concurrence`](../EC2/ClosedCore.lean#L49)<br>[`EC2.Closed.transverse_max`](../EC2/Semantics.lean#L72)<br>[`EC2.zero_has_every_unit_axis`](../EC2/ConcurrenceQuantum.lean#L122) |

## 2. 引理 1 及非平衡推广

| TeX 行 / 编号 | 对应关系 | 实际声明 |
|---|---|---|
| 144–154，(6) | 复矩形 Schatten–Hanner，任意同尺寸 X,Y 和任意实数 q≥2；补零不改变范数另证。主证明先做 Hermitian 对，再用双倍维数的自伴扩张。 | [`EC2.Closed.hanner`](../EC2/BlockExact.lean#L14)<br>[`EC2.complex_rectangular_hanner`](../EC2/HRect.lean#L93)<br>[`EC2.Closed.padding`](../EC2/BlockExact.lean#L20) |
| 156–168，(7) | 块对角 X 与反对角 Y；翻转两处符号保持奇异谱。q=2 取等由平方和，导数比较中以 heq 使用。 | [`EC2.Entropy.gramSpectrum_fromBlocks_neg`](../EC2/EntropyMatrixAlgebra.lean#L85)<br>[`EC2.Closed.block_hanner`](../EC2/BlockExact.lean#L35)<br>[`EC2.Entropy.spectralNorm_two_sq`](../EC2/EntropySpectral.lean#L30) |
| 169–171，208–209 | 任一类权重为零时等号成立；无须在零矩阵上求对数范数的导数。 | [`EC2.Closed.balanced_endpoint`](../EC2/BlockExact.lean#L113) |
| 173–180，(8) | 任意非零 Z 的实际对数范数导数，与归一化 Gram 边缘的自然熵相连。 | [`EC2.Closed.log_norm_derivative`](../EC2/BlockExact.lean#L48)<br>[`EC2.normalize_gram_matrix`](../EC2/QuantumEntropy.lean#L54)<br>[`EC2.normalized_block_entropy`](../EC2/QuantumEntropy.lean#L84) |
| 182–194，(9) | 含重合范数与零谱；右导数以 Ioi 2 表述。一般函数的导数前提由谱矩导数提供。 | [`EC2.Entropy.hasDerivAt_spectralNorm_two`](../EC2/EntropySpectral.lean#L35)<br>[`EC2.Entropy.hasDerivWithinAt_abs_rpow_self_zero`](../EC2/EntropyHanner.lean#L21)<br>[`EC2.Entropy.hanner_logarithmic_identity`](../EC2/EntropyScalar.lean#L189)<br>[`EC2.Closed.block_derivative`](../EC2/BlockExact.lean#L64) |
| 196–200，(10) | 实际 X,Y 和 M 满足迹一、总权重一；(7) 作为已证引理进入右导数比较。 | [`EC2.Closed.split_entropy`](../EC2/BlockExact.lean#L76)<br>[`EC2.Entropy.right_derivative_le_of_le`](../EC2/EntropyScalar.lean#L256) |
| 202–209，(11) | 直和熵等式，含零质量。weightedGramEntropy 使用自然单位；换底至 bits 有单独等式。 | [`EC2.Closed.split_balance`](../EC2/BlockExact.lean#L90)<br>[`EC2.weightedBlockEntropy_eq_weightedGramEntropy`](../EC2/BlockEntropy.lean#L20) |
| 211–222，(12) | 闭合。任意归一化 M；不再要求对角、反对角分别等重。四元 Shannon 熵减 h₂(x) 减一；平衡时严格抵消。 | [`EC2.Closed.general_block_entropy`](../EC2/ClosedCore.lean#L38)<br>[`EC2.Closed.balanced_cancellation`](../EC2/Semantics.lean#L90) |

## 3. 引理 2 的几何与秩约化

| TeX 行 / 编号 | 对应关系 | 实际声明 |
|---|---|---|
| 227–236 | 以实际 Pauli 期望给出完整的两比特 Bloch 分解；欧氏单位约束与 sqLength=1 一致。 | [`EC2.Closed.bloch_decomposition`](../EC2/BlochReadback.lean#L92)<br>[`EC2.pauli_expectation_left`](../EC2/ConcurrenceExpectations.lean#L14)<br>[`EC2.pauli_expectation_right`](../EC2/ConcurrenceExpectations.lean#L24)<br>[`EC2.pauli_expectation_joint`](../EC2/ConcurrenceExpectations.lean#L34)<br>[`EC2.ConcurrenceGeometry.sqLength_eq_one_iff_norm`](../EC2/ConcurrenceGeometry.lean#L40) |
| 246–250 | 任意二维子空间中的非零乘积向量；秩至多二的态具有乘积核向量，可局域酉搬到 01。 | [`EC2.subspace_contains_product`](../EC2/ConcurrenceKernel.lean#L19)<br>[`EC2.rank_le_two_product_kernel`](../EC2/ConcurrenceKernel.lean#L48)<br>[`EC2.rank_le_two_exists_local_kernel_face`](../EC2/ConcurrenceKernelTransport.lean#L90) |
| 252–259，(14) | 两列 Gram 分解、右酉整行、三个相位兼容；L,s,t,r 均非负。相位全定义，包含 L=0 和零列。 | [`EC2.ConcurrenceReduction.exists_rank_le_factor`](../EC2/ConcurrenceFactor.lean#L47)<br>[`EC2.exists_qubit_row_alignment`](../EC2/ConcurrenceAlignment.lean#L30)<br>[`EC2.Closed.compatible_phases`](../EC2/CanonicalForm.lean#L14)<br>[`EC2.Closed.canonical_form`](../EC2/CanonicalForm.lean#L98) |
| 261–272，(15) | ZᵀJZ 的显式矩阵、两个奇异值差、C=2Lt/N 的精确等式。引理 2 的直接证明只需列系综上界，额外等式独立给出。 | [`EC2.ConcurrenceBloch.canonicalDensity_trace`](../EC2/ConcurrenceBloch.lean#L51)<br>[`EC2.ConcurrenceAlgebra.canonical_spin_flip`](../EC2/ConcurrenceAlgebra.lean#L49)<br>[`EC2.Closed.gap_two`](../EC2/CanonicalExact.lean#L14)<br>[`EC2.Closed.canonical_concurrence`](../EC2/CanonicalExact.lean#L40) |
| 274–280，(16) | 未归一化局域 Bloch 坐标。 | [`EC2.ConcurrenceBloch.canonicalDensity_blochA`](../EC2/ConcurrenceBloch.lean#L59)<br>[`EC2.ConcurrenceBloch.canonicalDensity_blochB`](../EC2/ConcurrenceBloch.lean#L69) |
| 281–291，(17) | 实际迹给出的相关矩阵与 D 加两个修正项的分解。 | [`EC2.ConcurrenceBloch.canonicalDensity_correlation`](../EC2/ConcurrenceBloch.lean#L79)<br>[`EC2.ConcurrenceBloch.canonical_correlation_action`](../EC2/ConcurrenceBloch.lean#L94) |
| 293–297，(18) | 垂直面消去两个修正项，边缘向量为零也成立。 | [`EC2.ConcurrenceGeometry.corrections_vanish`](../EC2/ConcurrenceGeometry.lean#L238)<br>[`EC2.ConcurrenceGeometry.transverse_parallel`](../EC2/ConcurrenceGeometry.lean#L250) |
| 299–310，(19) | 公共垂向与 D 最小伸长，处理 c=0；局域酉协变后给出任意给定轴对的低秩结论。 | [`EC2.ConcurrenceGeometry.common_perpendicular`](../EC2/ConcurrenceGeometry.lean#L90)<br>[`EC2.ConcurrenceGeometry.diagAction_sqLength_lower`](../EC2/ConcurrenceGeometry.lean#L177)<br>[`EC2.ConcurrenceGeometry.fixed_axes_diagonal_lower`](../EC2/ConcurrenceGeometry.lean#L197)<br>[`EC2.ConcurrenceBloch.canonical_fixed_axes_correlation`](../EC2/ConcurrenceBloch.lean#L106)<br>[`EC2.rank_two_fixed_axis_concurrence`](../EC2/ConcurrenceRankTwo.lean#L20) |
| 314–320，(20) | 在已选计算基中对任意复 w,z 得到精确 2(‖w‖+‖z‖)；局域相位规约保持给定轴下的最大值。 | [`EC2.Closed.transverse_z_exact`](../EC2/CanonicalExact.lean#L79)<br>[`EC2.exists_nonnegative_antidiagonal_gauge`](../EC2/ConcurrenceAntidiagonalPhase.lean#L80)<br>[`EC2.transverseBound_localConj_phase`](../EC2/ConcurrencePhaseAxes.lean#L25)<br>[`EC2.transverse_correlation_zAxis_gauge`](../EC2/ConcurrenceGauge.lean#L19) |
| 322–324 | 固定切片凸、紧；支撑 Hermitian 空间维数与至多八条约束，严格双侧可行扰动给出极点秩二或零面。 | [`EC2.ConcurrenceReduction.convex_fixedSlice`](../EC2/ConcurrenceSlice.lean#L30)<br>[`EC2.ConcurrenceReduction.isCompact_fixedSlice`](../EC2/ConcurrenceSlice.lean#L39)<br>[`EC2.ConcurrenceReduction.finrank_hermitian`](../EC2/ConcurrenceReduction.lean#L39)<br>[`EC2.ConcurrenceReduction.exists_nonzero_hermitian_kernel_eight`](../EC2/ConcurrenceReduction.lean#L65)<br>[`EC2.ConcurrenceReduction.exists_feasible_supported_perturbation`](../EC2/ConcurrencePerturbation.lean#L104)<br>[`EC2.ConcurrenceReduction.extreme_fixedSlice_rank_or_zero`](../EC2/ConcurrenceSupport.lean#L111) |
| 326–332，(21) | 边缘对角和两个反对角元为零时的完整矩阵形状。 | [`EC2.Closed.zero_face_form`](../EC2/CanonicalForm.lean#L107) |
| 334–341，(22) | 实态的实对称矩阵 R=√ρ J√ρ，Wootters 根为 R 的绝对值谱，给出迹界。零面实际证明也可直接从实因子正交空心化得到零行列式系综。 | [`EC2.Closed.signedSpin_real_symmetric`](../EC2/SpectralReadback.lean#L72)<br>[`EC2.Closed.real_state_root`](../EC2/RealRoot.lean#L20)<br>[`EC2.Closed.real_state_concurrence`](../EC2/RealRoot.lean#L54)<br>[`EC2.ConcurrenceZeroFace.spin_trace_zero_of_antidiagonal`](../EC2/ConcurrenceZeroFace.lean#L137)<br>[`EC2.ConcurrenceZeroFace.exists_real_zero_determinant_factor`](../EC2/ConcurrenceZeroFace.lean#L104)<br>[`EC2.ConcurrenceZeroFace.concurrence_zero_of_diagonal_marginals_antidiagonal`](../EC2/ConcurrenceZeroFacePhase.lean#L29) |
| 343–348 | 有限维紧凸集等于极点的凸包（无需闭包）。给出固定切片上的有限极点分解与两步不等式。主证明沿用上游的闭凸包路线，连续性由已证 Wootters 谱公式得到。 | [`EC2.Chord.hull_extreme`](../EC2/ExtremeReadback.lean#L102)<br>[`EC2.Closed.fixedSlice_hull`](../EC2/ExtremeReadback.lean#L149)<br>[`EC2.Closed.finite_slice_reduction`](../EC2/ExtremeReadback.lean#L156)<br>[`EC2.ConcurrenceReduction.fixedSlice_bound_of_terminals`](../EC2/ConcurrenceSlice.lean#L124)<br>[`EC2.fixedSlice_rank_two_concurrence`](../EC2/ConcurrenceFull.lean#L47)<br>[`EC2.wootters_spectral`](../EC2/Wootters.lean#L13)<br>[`EC2.Closed.fixed_axis_concurrence`](../EC2/ClosedCore.lean#L49) |

## 4. 从纯态扩张到操作成本

| TeX 行 / 编号 | 对应关系 | 实际声明 |
|---|---|---|
| 353–363，(23) | 正向最大化见证和真实局域基，四个概率即 (1±κ)/4；平衡测量记录字段均有构造证明。 | [`EC2.Closed.positive_maximizer`](../EC2/MeasurementExact.lean#L10)<br>[`EC2.Closed.positive_measurement`](../EC2/MeasurementExact.lean#L22)<br>[`EC2.measurementProbability_balanced`](../EC2/MeasurementAlgebra.lean#L56) |
| 365–372，(24) | 给定任意允许轴，存在同一对 U,V 和同一个系数矩阵，使该链中两个不等式同时成立。 | [`EC2.Closed.measurement_chain`](../EC2/MeasurementExact.lean#L50) |
| 374–383，(25) | 偏迹得到四块归一系综，零概率项不影响混合与成本；得任意纯扩张的边缘下界。 | [`EC2.blockEnsemble_mix`](../EC2/BlockEnsemble.lean#L28)<br>[`EC2.blockEnsemble_cost`](../EC2/BlockEnsemble.lean#L54)<br>[`EC2.formationBits_auxiliary_le_blocks`](../EC2/BlockPureClosure.lean#L28)<br>[`EC2.Closed.pure_entropy`](../EC2/ClosedCore.lean#L61) |
| 385–392，(1) 的混态闭包 | 逐纯态选测量，再利用混合与偏迹相容、有限 Jensen 和对所有分解取下确界。 | [`EC2.marginalAB_mix`](../EC2/Measurements.lean#L121)<br>[`EC2.marginalAux_mix`](../EC2/Measurements.lean#L126)<br>[`EC2.formationBits_finite_jensen`](../EC2/ConvexRoofFormation.lean#L41)<br>[`EC2.Closed.strong_superadditivity`](../EC2/ClosedCore.lean#L69) |
| 394–396，(2)–(3) | 产品系综任意逼近；下界由实际强超可加性。递归张量态以 n+1 编号。 | [`EC2.exists_pure_ensemble_formationBits_lt`](../EC2/ConvexRoofFormation.lean#L65)<br>[`EC2.partnerEnsemble_mix`](../EC2/ConvexRoofProduct.lean#L62)<br>[`EC2.formationBits_partner_subadditivity`](../EC2/ConvexRoofProduct.lean#L116)<br>[`EC2.Closed.arbitrary_partner_additivity`](../EC2/ClosedCore.lean#L74)<br>[`EC2.Closed.formation_tensor_power`](../EC2/ClosedCore.lean#L83) |
| 396–402，正则化与 (4) | 只在所需双量子比特输入范围证明。每个可达速率受下界；有限真实协议构造上界；正则化极限唯一性给出原 HHT 接口。 | [`EC2.Operational.uniform_converse`](../EC2/AConverse.lean#L39)<br>[`EC2.Operational.achievable_above`](../EC2/ADirect.lean#L68)<br>[`EC2.Operational.achievable_one`](../EC2/ADirect.lean#L35)<br>[`EC2.Closed.regularized_limit`](../EC2/ClosedCore.lean#L87)<br>[`EC2.Closed.operational_regularization`](../EC2/Closed.lean#L7)<br>[`EC2.Closed.entanglement_cost_formula`](../EC2/Closed.lean#L11) |
| 402–405，误差 | 根保真度约定，两个常用 Bures 归一化，包括 HHT 式 (25)。维数可以随 n 变化。 | [`EC2.Error.lower`](../EC2/FFuchs.lean#L57)<br>[`EC2.Error.upper`](../EC2/FBures.lean#L98)<br>[`EC2.Error.hht25`](../EC2/HHMetric.lean#L28)<br>[`EC2.Error.error_equivalence`](../EC2/FFuchs.lean#L71)<br>[`EC2.Error.hht_error_equivalence`](../EC2/HHMetric.lean#L47) |
| 加强项，不增加前提 | 最小速率可达；允许每一块输出取有限 LOCC 可达集合的迹距离闭包；双容差、单块 Bures 版本同值。 | [`EC2.Operational.optimal_rate`](../EC2/Rate.lean#L66)<br>[`EC2.Operational.limitRate_iff`](../EC2/OperationalLimits.lean#L33)<br>[`EC2.Operational.limitRate_least`](../EC2/OperationalLimits.lean#L49)<br>[`EC2.Operational.twoTolerance_least`](../EC2/OperationalLimits.lean#L91) |

## 5. 原接口与闭合边界

以下为保留原 API 兼容性而继续存在的**条件式**。它们可以接受文献结果作为参数；不能用它们的公理表代替上面无文献参数的根。展开见 [Legacy.log](../evidence/accepted/Legacy.log)。原有 `EC2/` 文件逐字节保留；新证明另建文件，更新了顶层聚合入口 `EC2.lean`。

| 原条件入口 | 原需要 | 新入口 / 供给证明 |
|---|---|---|
| [`EC2.balanced_complex_rectangular_block_entropy`](../EC2/BlockEntropy.lean#L28) | 固定尺寸 RectangularHanner | [`EC2.Closed.balanced_block_entropy`](../EC2/ClosedCore.lean#L23)<br>[`EC2.complex_rectangular_hanner`](../EC2/HRect.lean#L93) |
| [`EC2.fixed_axis_concurrence`](../EC2/ConcurrenceFull.lean#L82) | WoottersSpectralFormula | [`EC2.Closed.fixed_axis_concurrence`](../EC2/ClosedCore.lean#L49)<br>[`EC2.wootters_spectral`](../EC2/Wootters.lean#L13) |
| [`EC2.strong_superadditivity`](../EC2/Targets.lean#L25) | 相应尺寸 Hanner、WoottersFormation、WoottersSpectralFormula | [`EC2.Closed.strong_superadditivity`](../EC2/ClosedCore.lean#L69)<br>[`EC2.wootters_formation`](../EC2/Wootters.lean#L37) |
| [`EC2.arbitrary_partner_additivity`](../EC2/Targets.lean#L35) | 同上 | [`EC2.Closed.arbitrary_partner_additivity`](../EC2/ClosedCore.lean#L74) |
| [`EC2.formation_tensor_power`](../EC2/Targets.lean#L55) | 所有有限尺寸 Hanner 与 Wootters 两式 | [`EC2.Closed.formation_tensor_power`](../EC2/ClosedCore.lean#L83) |
| [`EC2.entanglement_cost_formula`](../EC2/Targets.lean#L66) | 再需 HHTRegularization | [`EC2.Closed.entanglement_cost_formula`](../EC2/Closed.lean#L11)<br>[`EC2.Closed.operational_regularization`](../EC2/Closed.lean#L7) |

**不扩张结论的边界。** 文首 45–59 行是研究背景；Shor 的等价定理、Hastings 的一般反例等不是本稿的独立结论，也不是此包的外部推理前提。结论没有延伸到任意维数的指定子系统 AB、无限维系统或另加催化资源的 LOCC，也没有声称重建 HHT 在任意维数上的全部内容。此包验证的是原文命题；证明路线允许不同，例如实际零面证明与操作成本上下界。未把论文逐句视为 Lean 语法。

**阅读核验。** 本表列出直接命题和代表性的支撑步骤，不以声明数量代替范围判断。单个桥梁定理可能是全称条件蕴含；可由 [声明实录](../evidence/accepted/Statements.log) 检查最终根不接受未验证的文献证明、模型公理或证书。源文件内的 `noncomputable` 允许数学上的非构造定义，不是跳过内核证明。
