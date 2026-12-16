# 复验、依赖与验收边界

## 1. 这是哪个版本？

基准为 [LeoLam233/two-qubit-entanglement-cost 的固定提交](https://github.com/LeoLam233/two-qubit-entanglement-cost/commit/2f426c6306c1b13554163ea113235befc4ac06db)。[opening.json](../provenance/opening.json) 保留获取时的分支、提交、Git tree、来源 URL 与 93 个文件的 SHA-256。包内含[原始提交 ZIP](../provenance/upstream-2f426c6306c1b13554163ea113235befc4ac06db.zip)，便于离线对照。检查脚本会复算所有 blob 与目录 tree，检查 ZIP 的提交注释、CRC、存档摘要，同时核对扩充版中必须保持原样的 83 个文件。

| 对象 | 标识 |
|---|---|
| 开工时公开 main | `2f426c6306c1b13554163ea113235befc4ac06db` |
| Git tree | `cd67528c76f2c4ecc2c503a908081ca8b0de3a0c` |
| 原仓库 ZIP SHA-256 | `dade14dba88d09486d9e7cbd3b259cf47f0f30efeb64f3ae0be69c980dd4319c` |
| TeX SHA-256 | `ed841492e545143ebe6f4d58d4a7240fd94e431905811ad25613624701050fc5` |
| PDF SHA-256 | `a5b53f3ef8d94af464b957c7092510e478e1a6ff6e88011647ba0c986a3ff2b8` |

扩充版在 `EC2/` 下增加 57 个文件，共 6,452 行，顶层 `EC2.lean` 从 70 行增至 82 行。计入顶层入口与两份上游审计模块，项目 Lean 源文件共 129 份、14,048 行。这里的行数包含注释与空行，不包括 `verification/`、`scripts/` 及 `evidence/`。原稿、已发布 PDF 和原有 `EC2/` 下的 71 份源文件均逐字节保留。顶层入口在原始导入行后追加十二行，旧版的声明核验文件原样保留为 [Legacy.lean](../verification/Legacy.lean)。说明、校验脚本和重点声明表是本版的文件。

## 2. 先离线检查，再重放 Lean

进入解压后的项目根目录。以下前两条检查不会下载内容。没有现成 Lean 环境时，也可以先验证交付包的内部一致性。

```sh
sha256sum -c SHA256SUMS.txt
python3 scripts/check_release.py
```

`SHA256SUMS.txt` 覆盖除自身以外的交付文件。请在原样解压目录中运行；若要留存复验结果，建议使用相邻的全新目录。`check_release.py` 会按编译输入摘要核对当前源码与验证脚本，检查模块闭包及日志，交叉读取公理和类型清单、项目依赖边、关键声明的传递闭包与源码行号。**它不能代替重新构建或内核重放。** 如需确认文件传输的外部一致性，请再将整个 ZIP 的 SHA-256 与交付消息中的摘要比较。

### 官方固定版本

* Linux x86-64；Python ≥ 3.10（仅标准库）、Bash、curl；需要可创建符号链接的文件系统。首次自举建议预留至少 10 GiB 空闲磁盘，另计工具链。内存紧张可用 `--jobs 1`。完整依赖与重放可能较慢。
* [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0)，编译器提交 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`，Lake `5.0.0-src+eb6cafb`。Linux 发布包与所用程序的摘要分别在 [toolchain.sha256](../provenance/toolchain.sha256) 和 [toolchain-binaries.sha256](../provenance/toolchain-binaries.sha256)。
* [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) `56a005855ea17e0b0958f73ec801ae140b0a1679`；[Physlib](https://github.com/leanprover-community/physlib/tree/1eefcc45aa0d864b8c742e72de5d975b3ee3b15e) `1eefcc45aa0d864b8c742e72de5d975b3ee3b15e`。全部 10 个传递依赖按 [lake-manifest.json](../lake-manifest.json) 与 [sources.lock](../provenance/sources.lock) 固定，不执行 `lake update`。

可使用已安装的该版本工具链，或在装有 Elan 的系统上执行：

```sh
elan toolchain install leanprover/lean4:v4.35.0
export PATH="$(lean --print-prefix)/bin:$PATH"
lean --version
lake --version
command -v leanchecker leantar
```

应在本包根目录执行以上命令，令 Elan 读取 [lean-toolchain](../lean-toolchain)。使用官方 tar 包时，可直接将其 `bin` 目录放到 `PATH` 首位。确认 `lean`、`lake`、`leanchecker` 和 `leantar` 来自同一版本。

### 路径 A：首次从网络自举

```sh
bash scripts/bootstrap.sh --jobs 2 --work ../EC2-clean-check
```

该命令先执行 `python3 scripts/check_origin.py`，再运行 `python3 -u scripts/verify.py --clean` 并透传参数。默认临时工作目录为项目下 `EC2-verification`，示例显式指定了相邻目录。**目录必须尚不存在**；不会删除用户已有的项目或缓存。若要降低下载并发，追加 `--download-jobs 3`。出处为公开的 GitHub codeload 提交快照及官方 Mathlib 缓存。下载按文件验 SHA-256，不会自动接受内容变动；若上游重新压缩历史 ZIP 导致摘要变化，应核对来源或使用已验证的旧快照，不要删除哈希检查来绕过。

### 路径 B：复用已验证的依赖，项目和 Physlib 从空目录开始

```sh
bash scripts/bootstrap.sh --jobs 2 --work ../EC2-replay \
  --stage ../EC2-clean-check/deps
python3 scripts/check_cache_keys.py --stage ../EC2-clean-check/deps
```

`--stage` 指定的目录中需要有 `downloads/包名.zip`（十份完整依赖源码归档）和 `packages/包名/.lake/build/lib/lean/` 下的官方缓存。已有缓存按 [artifacts.lock.json](../provenance/artifacts.lock.json) 对 3,777 个模块的 `.olean`、`.olean.private`、`.olean.server` 和 `.ir` 共 15,108 项逐项核验。**不使用旧 EC2 或 Physlib 的编译结果。** 每次重建都会从锁定归档重新解出 Physlib，并把本项目源码复制到另一个目录，清除继承的 Lean 搜索路径，使用新的空输出目录，依导入关系直接执行 `lean -j2 -o …`。`--jobs` 是并行模块数，每个 Lean 进程为 `-j2`。本地的 `.lake` 不在这条编译路径中。

`check_cache_keys.py` 是独立来源检查：从十份源码归档在临时目录编译锁定的缓存键计算器，用固定的 [143 个入口](../provenance/cache-roots.txt) 重新导出与 [official-cache.tsv](../provenance/official-cache.tsv) 相符的 3,777 个归档键，另核对 52 个实际编译的 Physlib 模块的源文件摘要。它不依赖现成的 EC2 编译产物，默认读取包内的 `inputs.json`。如需与新结果对照，另加 `--inputs ../EC2-replay/logs/inputs.json`。参阅[来源核验实录](../provenance/cache-source-check.log)。

**实际测试范围。** 交付验收使用路径 B，依赖先按锁获取、再在单独的干净目录运行完整 `bootstrap.sh`。另外以路径 A 的下载和解包函数重新获取全部 10 份源码归档，并对 8 个官方缓存前缀各抽一个压缩包，核验 32 项解包产物；见[网络抽查](../provenance/network-probe.log)，可用 `python3 scripts/probe_downloads.py` 重做。路径 A 的单次从零下载并连续编译至重放没有作为本包验收记录。实际的整批 3,777 个源键和 15,108 项编译依赖载荷均已核对。源码包不包含第三方二进制缓存，完全离线重建须自备相符的工具链和依赖目录。

### 追加完整显式类型与底层定义回读

在路径 A 或路径 B 的构建完成后，按相应选项执行以下一条：

```sh
# 路径 A
python3 scripts/read_primitives.py --work ../EC2-clean-check
# 路径 B
python3 scripts/read_primitives.py --work ../EC2-replay --stage ../EC2-clean-check/deps
```

该脚本会按实际编译输入逐一比对 EC2 源码摘要，用已经构建的模块执行两份只读核对文件，将结果写入全新的 `WORK/supplemental/` 目录。交付的追加记录使用上述路径 B 的同一套模块，证明本身不依赖这两份文件。

### 按来源模块读回每个定理常量

```sh
# 路径 A
python3 scripts/read_all_theorems.py --work ../EC2-clean-check
# 路径 B
python3 scripts/read_all_theorems.py --work ../EC2-replay --stage ../EC2-clean-check/deps
```

按对应路径任选一条。在新的 `WORK/all-theorems/` 下记录 1,392 个项目定理常量的完整显式类型和逐项传递公理，并与既有模块来源清单及名称筛查结果交叉核对。没有依靠定理名称、可见性或命名空间前缀来判定来源。具体口径见下面第 3 节。

### 追加物理目标的直接类型核对

[PhysicalContracts.lean](../scripts/PhysicalContracts.lean) 不是从类型日志反向生成的声明清单。它逐项给出 25 个手写的期望类型，每次仅将一个已有声明指定为这一类型，不加证明参数、改写、适配引理或自动化策略。可按以下次序检查：

* 第 17、25、32、40 行检查 (1)–(4)。直接写出 AA′:BB′、两种偏迹、形成纠缠的单位、按正整数索引的目标态、Bell 对消耗、有限自适应 LOCC、半迹范数误差和速率下确界。
* 第 54–117 行检查 (5)、(6)、(12)、(13)、(25) 与一般双量子比特 Wootters 谱公式。指数是任意实数，指定轴的符号和退化情形未删去。
* 第 121–200 行把密度矩阵、纯系综下确界、矩阵元求和与张量乘积、Bell 资源、协议保迹与保正、误差和正则化等基础对象连接到具体定义。

```sh
# 路径 A
python3 scripts/check_contracts.py --work ../EC2-clean-check
# 路径 B
python3 scripts/check_contracts.py --work ../EC2-replay --stage ../EC2-clean-check/deps
```

只需执行与构建路径匹配的一条，结果写入新的 `WORK/contracts/`。第一遍在只读的已编译环境中要求原来的 25 项类型全部通过。第二遍在临时副本里对每项做一处故意的改动，例如翻转 (1) 的不等号、将 (4) 的下确界改为上确界、调换偏迹下标。脚本要求每一行都因**类型不匹配**被拒绝，并核实行号，语法报错或程序异常不算。该副本不属于 Lean 项目，也不保留为项目源码；记录含逐项替换、拒绝原因和摘要。两遍都是额外的类型比对，不会向证明增加常量。判定原文与手写目标是否相符仍需阅读目标；类型比对不是独立内核，也不是证明本身。

### 可选：普通 Lake 工作流

保留了上游的 `lakefile.toml`、`lake-manifest.json` 和 `lean-toolchain`。若使用普通 Git 依赖检出，可在另一个解压副本上尝试：

```sh
lake exe cache get
lake build
lake env lean verification/Statements.lean
lake env lean verification/KernelAudit.lean
lake env leanchecker --fresh -v EC2
```

这是给已有 Lake 环境的替代操作，不是本次验收执行记录。若要复现交付的日志结构，请使用上面的固定源码归档流程。

## 3. 结果如何判读

验收步骤、源码范围与最终状态见 [result.json](../evidence/accepted/result.json)。复验输出写入指定工作目录的 `logs/`，不会写回下表链接所指的交付证据。比较时允许时间戳、路径、耗时、警告及并行任务完成顺序有差异；检查项目源码摘要、依赖版本、根类型、许可公理与返回码。

| 证据 | 含义 |
|---|---|
| [bootstrap.log](../evidence/accepted/bootstrap.log) | 本次完整干净复验的命令行输出，含依赖载荷核验及各阶段调用 |
| [PhysicalContracts.lean](../scripts/PhysicalContracts.lean) · [核对实录](../evidence/contracts/PhysicalContracts.log) · [故意错配对照](../evidence/contracts/negative-controls.json) | 25 个手写展开目标与相应声明做类型比对，另做 25 个负对照；判读见上 |
| [inputs.json](../evidence/accepted/inputs.json) · [audit-inputs.json](../evidence/accepted/audit-inputs.json) | 实际 181 个输入模块的摘要、本地导入关系、是否位于聚合根闭包内；另记核验源码与核验脚本摘要 |
| [build.log](../evidence/accepted/build.log) · [modules/](../evidence/accepted/modules/) | 129 个 EC2 模块和 52 个 Physlib 模块全部从源码编译；各模块命令、输出和退出码。保留全部提示，模块日志内共 214 处 `warning:`，其中原有文件 110 处、新文件 104 处；均成功编译 |
| [leanchecker-fresh.log](../evidence/accepted/leanchecker-fresh.log) | `leanchecker --fresh -v EC2` 的实际重放标记和退出码。使用该 Lean 版本自身的内核从空环境重放根与导入常量，并非另一个独立实现的内核 |
| [Statements.log](../evidence/accepted/Statements.log) · [Explicit.log](../evidence/accepted/Explicit.log) | 132 个重点类型及对应公理；第二份保留显式参数、宇宙及类型中出现的证明项，关闭记号缩写，不是打印整份定理证明体 |
| [Definitions.log](../evidence/accepted/Definitions.log) · [PrimitiveReadback.log](../evidence/supplemental/PrimitiveReadback.log) | 91 项主定义展开；后者进一步读取半正定性、按项偏迹、纯态、凸屋顶、Bell 态、切片与编码量 |
| [Legacy.log](../evidence/accepted/Legacy.log) | 原始带文献前提的接口及其公理表。旧入口看似同样只用标准公理，仍须读它的完整参数 |
| [Inventory.log](../evidence/accepted/Inventory.log) · [AllPublicTypes.log](../evidence/accepted/AllPublicTypes.log) · [AllPublicAxioms.log](../evidence/accepted/AllPublicAxioms.log) | 从已导入环境枚举 `EC2.` 命名空间内的定理，再按公开名称筛选；这一筛查集的 928 项类型与传递公理检查 |
| [AllExplicit.log](../evidence/supplemental/AllExplicit.log) · [readback-inputs.json](../evidence/supplemental/readback-inputs.json) | 同一筛查集的 928 项完全显式类型，关闭记号与证明省略，检查没有输出截断标记；另记追加核对文件摘要 |
| [AllKernelTypes.log](../evidence/all-theorems/AllKernelTypes.log) · [theorem-index.json](../evidence/all-theorems/theorem-index.json) · [输入摘要](../evidence/all-theorems/theorem-inputs.json) | 所有 1,392 个项目定理常量的显式类型、日志行号和逐项传递公理，不先按名称过滤 |
| [root-axioms.json](../evidence/accepted/root-axioms.json) · [public-axioms.json](../evidence/accepted/public-axioms.json) | 从 Lean 原始输出提取的机器可读公理表 |
| [KernelAudit.log](../evidence/accepted/KernelAudit.log) · [project-edges.json](../evidence/accepted/project-edges.json) · [selected-project-closure.json](../evidence/accepted/selected-project-closure.json) | 不按定理命名空间过滤，按来源模块枚举所有项目常量；独立遍历依赖；本项目内部的直接边、132 个重点声明各自在项目内的传递闭包（含自身） |

`EC2` 的导入闭包覆盖 127 个项目模块。唯一额外的两个项目文件是 `ConcurrenceAxiomCheck` 和 `EntropyAxiomCheck`，只做上游检查、不增加证明，故在干净构建中另编译。原 `evidence/` 内四份 Lean 审计脚本均分别重跑。原四份核验的记录各按文件名放在 `evidence/accepted/`。

**计数与覆盖。** [声明索引](DECLARATIONS.tsv) 的每一行对应一个定理常量。源文件中的 `theorem` / `lemma` 声明有 905 条，其中公开 890 条，私有 15 条；另有 487 个常量来自等式生成、投影、递归器、实例等。按源文件归属，905 条中 445 条沿用原稿基准、460 条来自本版。索引的 `line` 是源文件内显式声明的起始行，其余留空。`kernel_start` 和 `kernel_end` 是完整显式类型在 [AllKernelTypes.log](../evidence/all-theorems/AllKernelTypes.log) 中的起止行。`paper_map` 和 `selected_readback` 分别表示出现在[对照表](CLAIM_MAP.md)及 132 项重点实录中的声明。两组并集有 182 项。可以用下列命令按完整名称读回其中任一项，也可以查询私有声明：

```sh
python3 scripts/lookup_theorem.py EC2.Closed.strong_superadditivity
python3 scripts/lookup_theorem.py EC2.Closed.entanglement_cost_formula --explicit --deps
python3 scripts/lookup_theorem.py _private.EC2.ADistance.0.EC2.Operational.compact_lower
```

**三项互补检查。**

1. 通过 `#print axioms` 核对 132 个重点声明与按名称筛选的 928 项。名称筛选只取 `EC2.` 命名空间，并排除名称段以 `_`、`eq_` 或 `match_数字` 开头者。这是便于阅读的筛选规则，不能精确识别源码中的人为命名项。928 项中 889 项为显式的公开 `theorem` / `lemma`，另有 39 项来自生成或实例等；筛选会漏掉 `EC2.Entropy.eq_zero_of_nonneg_mass_zero` 和私有项。
2. [AllKernelTypes.lean](../scripts/AllKernelTypes.lean) 直接按**来源模块**枚举全部 1,392 个定理常量，逐项读取类型和 `collectAxioms`，覆盖前述漏项；重叠的 928 项与名称筛查结果核对一致。
3. [KernelAudit.lean](../verification/KernelAudit.lean) 按来源模块枚举项目常量，再从全部安全项递归访问定义与定理中引用的常量。共 1,689 个项目常量，其中 1,684 个安全起点；连同外部依赖共访问 65,173 个常量。以上观察程序均在证明编译后才运行，未被任何证明模块导入。

每个主根和所检查的全部安全常量的依赖只用到 `propext`、`Classical.choice`、`Quot.sound` 的子集。5 个名为 `_unsafe_rec` 的编译实现由 Lean 为原 `ConsequencesTensorDefs.lean` 中的递归定义生成，单独列出，**从所有安全项目声明均不可达**。脚本要求名单精确匹配；不能用这种分类放过新的声明。具体数量与名称见 [result.json](../evidence/accepted/result.json) 的 `audit.dependency_walk`。源码卫生检查另行排除新增公理、承认、未经内核核验的计算途径和不透明声明。常规 `noncomputable` 表示允许非构造数学，不跳过内核检查。

**语义检查另行进行。** 旧条件声明同样可能只依赖许可的标准公理。应当结合[逐项映射](CLAIM_MAP.md)、[证明导读](PROOF_GUIDE.md)、[重点根的原始类型](ROOT_READBACK.md)、定义展开及最终声明的依赖图，确认没有把所要证明的结论变成用户必须提供的假设、模型字段或未证的证书。这个比对是对原文与 Lean 陈述的语义审阅，不是机器自动判读自然语言或外部同行评审。
