# 双量子比特纠缠成本：无文献前提的 Lean 证明

[原稿 PDF](manuscript/EC2_PROOF.pdf) · [TeX](manuscript/EC2_PROOF.tex) · [原文逐项对照](docs/CLAIM_MAP.md) · [重点入口的实际类型](docs/ROOT_READBACK.md) · [证明导读](docs/PROOF_GUIDE.md) · [复验](docs/VERIFICATION.md) · [验收记录](evidence/accepted/result.json)

这是基于 Dehao Lin 的 [Entanglement cost of every two-qubit state](https://github.com/LeoLam233/two-qubit-entanglement-cost/tree/2f426c6306c1b13554163ea113235befc4ac06db) 的本地形式化扩充包。固定版本为 `2f426c6306c1b13554163ea113235befc4ac06db`，不随上游分支变动。保留上游论文、依赖锁、全部 `EC2/` 原文件和原始核验文件；新增证明另建文件，更新聚合入口、核验流程和说明。本包不代表上游已合并或发布这些改动。论文第 65–68 行描述的是原版的条件接口。

## 从这里开始核对

在 Lean 中 `import EC2`。下列声明位于 `EC2.Closed` 名字空间。**它们不要求调用者再证明 Hanner、Wootters 或正则化定理。** 旧名字仍可用，仍是条件式；原版与本版的区别见[接口对照](docs/CLAIM_MAP.md#5-原接口与闭合边界)。

| 论文命题 | 入口（省略 `EC2.Closed.`） | 关键范围 |
|---|---|---|
| (1) 形成纠缠强超可加性 | [strong_superadditivity](EC2/ClosedCore.lean#L69) | 任意混态 Ω；A、B 各一量子比特，A′、B′ 维数任意且独立 |
| (2) 任意有限维伙伴可加性 | [arbitrary_partner_additivity](EC2/ClosedCore.lean#L74) | 双量子比特 ρ 与任意有限维双体态 σ，得到等式 |
| (3) 全部正整数张量幂 | [formation_tensor_power](EC2/ClosedCore.lean#L83) | 对每个 n ≥ 1，给出 n W(C(ρ)) |
| (4) 操作性稀释成本 | [entanglement_cost_formula](EC2/Closed.lean#L11) | 从真实 Bell 对、有限自适应 LOCC 协议与趋零迹距离出发，成本为 W(C(ρ)) |
| 引理 1，(5) | [balanced_block_entropy](EC2/ClosedCore.lean#L23) | 任意复矩形块，含零权；[非平衡 (12)](EC2/ClosedCore.lean#L38) 另证 |
| 引理 2，(13) | [fixed_axis_concurrence](EC2/ClosedCore.lean#L49) | 每一允许的边缘轴对；包括满秩态、退化边缘与零 Bloch 向量 |

可直接查看[实际类型与公理实录](evidence/accepted/Statements.log)、[完全显式参数的类型](evidence/accepted/Explicit.log)、[物理定义展开](evidence/accepted/Definitions.log)和[语义核对等式](EC2/Semantics.lean)。另有一份[手写的物理目标类型](scripts/PhysicalContracts.lean)，可先看前四项：直接展开两条偏迹、二进熵和按迹距离定义的可达速率。只看 `#print axioms` 无法排除把困难定理写成参数的情形，所以同时列出实际类型和定义。支撑引理仍可接受普通数学条件，不能把它们和闭合根混读。

**对象。** 复密度矩阵恰为半正定且迹一的矩阵。按 AA′:BB′ 分组，AB 与 A′B′ 均为真实偏迹。形成纠缠取所有有限纯态系综的平均边缘熵下确界，熵以比特计。令 W(c) = h₂((1+√(1−c²))/2)。[谱读数](EC2/SpectralReadback.lean)从 ρ(σᵧ⊗σᵧ)ρ̄(σᵧ⊗σᵧ) 的特征多项式取根，按代数重数开非负平方根并降序排列，得到唯一列表 (a,b,c,d)。同一声明给出 C = max(0,a−b−c−d)、形成纠缠、可达最小速率及成本。

**操作含义。** [成本的定义](EC2/ConsequencesLOCC.lean)是可达速率集合的下确界。资源为 k 个普通 Bell 对，k 可为零；每个块长 N=n+1 允许自己的有限、自适应、局域 Kraus 树，逐节点完备，所有分支均保留；无统一轮数上界。k/N 趋于所报速率，输出与 N 份目标态的迹距离趋零。[正则化](EC2/Closed.lean#L7)和[最小速率可达](EC2/Rate.lean#L66)在这里都是结论。允许每个块长的输出属于可达集的迹距离闭包、或采用 HHT 双容差 Bures 约定，[最小值仍相同](EC2/OperationalLimits.lean)。

## 一次核验

在解压根目录中，用 Linux x86-64、Lean 4.35.0、Bash、Python 3.10+ 和 curl：

```sh
sha256sum -c SHA256SUMS.txt
python3 scripts/check_release.py
bash scripts/bootstrap.sh --jobs 2 --work ../EC2-clean-check
```

最后一条会下载锁定依赖，目标目录须尚不存在。用已按哈希核对的依赖副本离线复验，见[运行说明](docs/VERIFICATION.md)。源码包不含 Lean 二进制或第三方预编译库。实际验收使用预先取得并逐项核验的依赖，直接调用锁定版本的 Lean、`leanchecker --fresh -v EC2`。全部 129 个本项目模块和 52 个 Physlib 模块从空输出目录编译；按来源模块对 [1,392 个定理常量](evidence/all-theorems/theorem-index.json)逐项记录显式类型和传递公理，包含源文件中 905 条 `theorem` / `lemma` 声明及其余自动生成等条目。另为 132 个重点声明导出[项目内传递依赖](evidence/accepted/selected-project-closure.json)。这些数字不是论文独立命题数。仅观察到 `propext`、`Classical.choice`、`Quot.sound` 三项标准公理。

只读某一项的类型和公理，无需本地安装 Lean：

```sh
python3 scripts/lookup_theorem.py EC2.Closed.strong_superadditivity
python3 scripts/lookup_theorem.py EC2.Closed.entanglement_cost_formula --explicit
```

如需同时列出项目内传递依赖，追加 `--deps`。这只是读取包内记录，不能代替复验。

## 版本与署名

上游论文及原始文档作者为 **Dehao Lin**，原始内容采用 [CC BY 4.0](LICENSE-CONTENT.md)；原始代码与脚本采用 [MIT](LICENSE)。扩充内容为本地辅助形式化及核验说明。保留 [引用信息](CITATION.cff) 和[完整原始包的来源及哈希](provenance/opening.json)。[Zenodo](https://doi.org/10.5281/zenodo.24399843) 属于论文的既有记录。本包不主张改变第三方依赖或所引文献的许可。
