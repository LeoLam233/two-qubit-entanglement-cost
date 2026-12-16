# 重点入口的 Lean 输出

从 [Statements.log](../evidence/accepted/Statements.log) 原样提取下列类型及对应公理行。阅读时注意前面的量词和对象条件。默认打印器有时将类型中出现的证明项写作 ⋯；[完全显式版本](../evidence/accepted/Explicit.log)关闭这一缩写。包括私有项在内的全部定理常量也有[无省略的显式类型](../evidence/all-theorems/AllKernelTypes.log)。

## 1. 主定理：式 (1)–(4)

### 式 (1)，任意混态

```text
@EC2.Closed.strong_superadditivity : ∀ {a b : Type} [inst : Fintype a] [inst_1 : Fintype b] [inst_2 : DecidableEq a]
  [inst_3 : DecidableEq b] [inst_4 : Nonempty a] [inst_5 : Nonempty b] (Ω : MState ((EC2.Q × a) × EC2.Q × b)),
  EC2.formationBits (EC2.marginalAB Ω) + EC2.formationBits (EC2.marginalAux Ω) ≤ EC2.formationBits Ω
'EC2.Closed.strong_superadditivity' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 式 (2)，任意有限维伙伴

```text
@EC2.Closed.arbitrary_partner_additivity : ∀ {a b : Type} [inst : Fintype a] [inst_1 : Fintype b]
  [inst_2 : DecidableEq a] [inst_3 : DecidableEq b] [inst_4 : Nonempty a] [inst_5 : Nonempty b]
  (ρ : MState (EC2.Q × EC2.Q)) (σ : MState (a × b)),
  EC2.formationBits (EC2.partnerProduct ρ σ) = EC2.formationBits ρ + EC2.formationBits σ
'EC2.Closed.arbitrary_partner_additivity' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 式 (3)，任意正整数张量幂

```text
EC2.Closed.formation_tensor_power : ∀ (ρ : MState (EC2.Q × EC2.Q)) (n : ℕ) (hn : 0 < n),
  EC2.formationBits (EC2.qubitTensorPower ρ n hn) = ↑n * EC2.Entropy.wBits (EC2.concurrence ρ)
'EC2.Closed.formation_tensor_power' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 式 (4)，操作成本

```text
EC2.Closed.entanglement_cost_formula : ∀ (ρ : MState (EC2.Q × EC2.Q)),
  EC2.Operational.entanglementCost ρ = ENNReal.ofReal (EC2.Entropy.wBits (EC2.concurrence ρ))
'EC2.Closed.entanglement_cost_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 排除无穷大

```text
EC2.Closed.entanglement_cost_finite : ∀ (ρ : MState (EC2.Q × EC2.Q)), EC2.Operational.entanglementCost ρ ≠ ⊤
'EC2.Closed.entanglement_cost_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 实数值形式

```text
EC2.Closed.entanglement_cost_real_formula : ∀ (ρ : MState (EC2.Q × EC2.Q)),
  (EC2.Operational.entanglementCost ρ).toReal = EC2.Entropy.wBits (EC2.concurrence ρ)
'EC2.Closed.entanglement_cost_real_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 2. 引理、推广与纯态桥梁

### 引理 1，式 (5)

```text
@EC2.Closed.balanced_block_entropy : ∀ {r s : Type} [inst : Fintype r] [inst_1 : Fintype s] [inst_2 : DecidableEq r]
  [inst_3 : DecidableEq s] (M : Matrix (EC2.Q × r) (EC2.Q × s) ℂ) (x y : ℝ) (hM : EC2.matrixWeight M = 1),
  EC2.matrixWeight (EC2.matrixBlock M 0 0) = x / 2 →
    EC2.matrixWeight (EC2.matrixBlock M 0 1) = y / 2 →
      EC2.matrixWeight (EC2.matrixBlock M 1 0) = y / 2 →
        EC2.matrixWeight (EC2.matrixBlock M 1 1) = x / 2 →
          x + y = 1 →
            EC2.Entropy.wBits |x - y| + ∑ i, ∑ j, EC2.weightedBlockEntropy (EC2.matrixBlock M i j) ≤
              EC2.entropyBits (EC2.gramState M hM)
'EC2.Closed.balanced_block_entropy' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 式 (12)，无需平衡

```text
@EC2.Closed.general_block_entropy : ∀ {r s : Type} [inst : Fintype r] [inst_1 : Fintype s] [inst_2 : DecidableEq r]
  [inst_3 : DecidableEq s] (M : Matrix (EC2.Q × r) (EC2.Q × s) ℂ) (hM : EC2.matrixWeight M = 1),
  EC2.Entropy.wBits |EC2.diagonalMass M - EC2.offDiagonalMass M| +
            ∑ i, ∑ j, EC2.weightedBlockEntropy (EC2.matrixBlock M i j) +
          EC2.fourOutcomeBits M -
        Real.binEntropy (EC2.diagonalMass M) / Real.log 2 -
      1 ≤
    EC2.entropyBits (EC2.gramState M hM)
'EC2.Closed.general_block_entropy' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 引理 2，式 (13)

```text
EC2.Closed.fixed_axis_concurrence : ∀ (ρ : MState (EC2.Q × EC2.Q)) (n m : EC2.ConcurrenceGeometry.Vec3),
  EC2.IsMarginalAxis (EC2.marginalBlochA ρ) n →
    EC2.IsMarginalAxis (EC2.marginalBlochB ρ) m → EC2.concurrence ρ ≤ EC2.transverseBound ρ n m
'EC2.Closed.fixed_axis_concurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 式 (25)

```text
@EC2.Closed.pure_entropy : ∀ {a b : Type} [inst : Fintype a] [inst_1 : Fintype b] [inst_2 : DecidableEq a]
  [inst_3 : DecidableEq b] [inst_4 : Nonempty a] [inst_5 : Nonempty b] (ψ : Ket ((EC2.Q × a) × EC2.Q × b)),
  EC2.formationBits (EC2.marginalAB (MState.pure ψ)) + EC2.formationBits (EC2.marginalAux (MState.pure ψ)) ≤
    EC2.entropyBits (MState.pure ψ).traceRight
'EC2.Closed.pure_entropy' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 3. 实际状态和凸屋顶

### 密度矩阵的充要条件

```text
@EC2.Closed.density_iff : ∀ {d : Type} [inst : Fintype d] [inst_1 : DecidableEq d] (X : Matrix d d ℂ),
  (∃ ρ, ρ.m = X) ↔ X.PosSemidef ∧ X.trace = 1
'EC2.Closed.density_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 形成纠缠的实数下确界

```text
@EC2.Closed.formation_inf : ∀ {a b : Type} [inst : Fintype a] [inst_1 : Fintype b] [inst_2 : DecidableEq a]
  [inst_3 : DecidableEq b] [inst_4 : Nonempty a] [inst_5 : Nonempty b] (ρ : MState (a × b)),
  IsGLB
    {r | ∃ ι x e, Ensemble.mix ↑e = ρ ∧ r = ∑ i, ↑(e.distr i) * EC2.entropyBits (MState.pure (e.states i)).traceRight}
    (EC2.formationBits ρ)
'EC2.Closed.formation_inf' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 指定边缘的偏迹

```text
@EC2.Closed.physical_AB : ∀ {a b : Type} [inst : Fintype a] [inst_1 : Fintype b] [inst_2 : DecidableEq a]
  [inst_3 : DecidableEq b] (Ω : MState ((EC2.Q × a) × EC2.Q × b)) (i j : EC2.Q × EC2.Q),
  (EC2.marginalAB Ω).m i j = ∑ p, Ω.m ((i.1, p.1), i.2, p.2) ((j.1, p.1), j.2, p.2)
'EC2.Closed.physical_AB' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 辅助边缘的偏迹

```text
@EC2.Closed.physical_aux : ∀ {a b : Type} [inst : Fintype a] [inst_1 : Fintype b] [inst_2 : DecidableEq a]
  [inst_3 : DecidableEq b] (Ω : MState ((EC2.Q × a) × EC2.Q × b)) (i j : a × b),
  (EC2.marginalAux Ω).m i j = ∑ p, Ω.m ((p.1, i.1), p.2, i.2) ((p.1, j.1), p.2, j.2)
'EC2.Closed.physical_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 重排后乘积态的矩阵元

```text
@EC2.Closed.physical_product : ∀ {a b : Type} [inst : Fintype a] [inst_1 : Fintype b] [inst_2 : DecidableEq a]
  [inst_3 : DecidableEq b] (ρ : MState (EC2.Q × EC2.Q)) (σ : MState (a × b)) (i j : (EC2.Q × a) × EC2.Q × b),
  (EC2.partnerProduct ρ σ).m i j = ρ.m (i.1.1, i.2.1) (j.1.1, j.2.1) * σ.m (i.1.2, i.2.2) (j.1.2, j.2.2)
'EC2.Closed.physical_product' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Pauli 重构

```text
EC2.Closed.bloch_decomposition : ∀ (ρ : MState (EC2.Q × EC2.Q)),
  ρ.m =
    (1 / 4) •
      (1 + Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (EC2.Pauli.observable (EC2.marginalBlochA ρ)) 1 +
          Matrix.kroneckerMap (fun x1 x2 => x1 * x2) 1 (EC2.Pauli.observable (EC2.marginalBlochB ρ)) +
        ∑ i,
          ∑ j,
            ↑(EC2.correlationMatrix ρ i j) •
              Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (EC2.Closed.pauli i) (EC2.Closed.pauli j))
'EC2.Closed.bloch_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 真实切片的有限极点分解与两步界

```text
EC2.Closed.finite_slice_reduction : ∀ (H : HermitianMat (Fin 4) ℂ) (h : H ∈ EC2.ConcurrenceReduction.fixedSlice),
  ∃ ι x w Z,
    ∃ (hz : ∀ (i : ι), Z i ∈ Set.extremePoints ℝ EC2.ConcurrenceReduction.fixedSlice),
      (∀ (i : ι), 0 ≤ w i) ∧
        ∑ i, w i = 1 ∧
          ∑ i, w i • Z i = H ∧
            EC2.concurrence (EC2.ConcurrenceReduction.sliceState H h) ≤
                ∑ i, w i * EC2.concurrence (EC2.ConcurrenceReduction.sliceState (Z i) ⋯) ∧
              ∑ i, w i * EC2.concurrence (EC2.ConcurrenceReduction.sliceState (Z i) ⋯) ≤
                  ∑ i, w i * EC2.ConcurrenceReduction.sliceWitness (Z i) ∧
                ∑ i, w i * EC2.ConcurrenceReduction.sliceWitness (Z i) = EC2.ConcurrenceReduction.sliceWitness H
'EC2.Closed.finite_slice_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 4. 文献输入的无条件证明

### 复矩形 Schatten–Hanner 的显式型

```text
@EC2.Closed.hanner : ∀ {r s : Type} [inst : Fintype r] [inst_1 : Fintype s] [inst_2 : DecidableEq r] [DecidableEq s]
  (X Y : Matrix r s ℂ) (q : ℝ),
  2 ≤ q →
    EC2.Entropy.rectSchattenNorm (X + Y) q ^ q + EC2.Entropy.rectSchattenNorm (X - Y) q ^ q ≤
      (EC2.Entropy.rectSchattenNorm X q + EC2.Entropy.rectSchattenNorm Y q) ^ q +
        |EC2.Entropy.rectSchattenNorm X q - EC2.Entropy.rectSchattenNorm Y q| ^ q
'EC2.Closed.hanner' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 全部尺寸的接口

```text
EC2.complex_rectangular_hanner : EC2.Literature.ComplexRectangularHanner
'EC2.complex_rectangular_hanner' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 凸屋顶 concurrence 的谱式接口

```text
EC2.wootters_spectral : EC2.ConcurrenceReduction.WoottersSpectralFormula
'EC2.wootters_spectral' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 形成纠缠公式接口

```text
EC2.wootters_formation : EC2.Literature.WoottersFormation
'EC2.wootters_formation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 非自伴乘积的特征多项式，含全部代数重数

```text
EC2.ordered_wootters : ∀ (ρ : MState (EC2.Q × EC2.Q)),
  ∃ d,
    (∀ (i : Fin 4), 0 ≤ d i) ∧
      Antitone d ∧
        (EC2.twoQubitMatrix ρ * EC2.physicalFlip ρ).charpoly = ∏ i, (Polynomial.X - Polynomial.C (↑(d i) ^ 2)) ∧
          EC2.concurrence ρ = Max.max 0 (d 0 - d 1 - d 2 - d 3) ∧
            EC2.formationBits ρ = EC2.Entropy.wBits (Max.max 0 (d 0 - d 1 - d 2 - d 3))
'EC2.ordered_wootters' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 有序根的唯一性

```text
EC2.Closed.roots_unique : ∀ (ρ : MState (EC2.Q × EC2.Q)),
  ∃! d,
    (∀ (i : Fin 4), 0 ≤ d i) ∧
      Antitone d ∧
        (EC2.twoQubitMatrix ρ * EC2.physicalFlip ρ).charpoly = ∏ i, (Polynomial.X - Polynomial.C (↑(d i) ^ 2))
'EC2.Closed.roots_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 正则化极限

```text
EC2.Closed.regularized_limit : ∀ (ρ : MState (EC2.Q × EC2.Q)),
  Filter.Tendsto (fun n => EC2.formationBits (EC2.qubitTensorPowerSucc ρ n) / ↑(n + 1)) Filter.atTop
    (nhds (EC2.formationBits ρ))
'EC2.Closed.regularized_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 操作成本与正则化的一致性接口

```text
EC2.Closed.operational_regularization : EC2.Operational.HHTRegularization
'EC2.Closed.operational_regularization' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 新证明返回的命题具体是什么？

以下是 [Definitions.log](../evidence/accepted/Definitions.log) 中的原始定义。注意它们作为结论和作为前提的区别：本节的新声明直接构造这些命题的证明。

```text
def EC2.Entropy.RectangularHanner.{u_5, u_6} : (r : Type u_5) →
  (s : Type u_6) → [Fintype r] → [Fintype s] → [DecidableEq r] → [DecidableEq s] → Prop :=
fun r s [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s] =>
  ∀ (X Y : Matrix r s ℂ) (q : ℝ),
    2 ≤ q →
      EC2.Entropy.rectSchattenNorm (X + Y) q ^ q + EC2.Entropy.rectSchattenNorm (X - Y) q ^ q ≤
        (EC2.Entropy.rectSchattenNorm X q + EC2.Entropy.rectSchattenNorm Y q) ^ q +
          |EC2.Entropy.rectSchattenNorm X q - EC2.Entropy.rectSchattenNorm Y q| ^ q
def EC2.Literature.ComplexRectangularHanner : Prop :=
∀ (r s : Type) [inst : Fintype r] [inst_1 : Fintype s] [inst_2 : DecidableEq r] [inst_3 : DecidableEq s],
  EC2.Entropy.RectangularHanner r s
def EC2.Literature.WoottersFormation : Prop :=
∀ (ρ : MState (EC2.Q × EC2.Q)), EC2.formationBits ρ = EC2.Entropy.wBits (EC2.concurrence ρ)
def EC2.ConcurrenceReduction.WoottersSpectralFormula : Prop :=
∀ (ρ : MState (EC2.Q × EC2.Q)),
  EC2.concurrence ρ = EC2.ConcurrenceReduction.spectralConcurrence (EC2.ConcurrenceReduction.qubitHermitian ρ)
def EC2.Operational.HHTRegularization : Prop :=
∀ (ρ : MState (EC2.Q × EC2.Q)) (c : ℝ),
  Filter.Tendsto (fun n => EC2.formationBits (EC2.qubitTensorPowerSucc ρ n) / ↑(n + 1)) Filter.atTop (nhds c) →
    EC2.Operational.entanglementCost ρ = ENNReal.ofReal c
```

## 5. 操作性结论与误差约定

### 从真实谱直接读出最小可达速率和成本

```text
EC2.Closed.spectral_readback : ∀ (ρ : MState (EC2.Q × EC2.Q)),
  ∃ a b c d,
    EC2.Closed.orderedRoots ρ = [a, b, c, d] ∧
      0 ≤ d ∧
        d ≤ c ∧
          c ≤ b ∧
            b ≤ a ∧
              EC2.concurrence ρ = Max.max 0 (a - b - c - d) ∧
                EC2.formationBits ρ = EC2.Entropy.wBits (Max.max 0 (a - b - c - d)) ∧
                  IsLeast {R | EC2.Operational.AchievableDilutionRate ρ R}
                      (EC2.Entropy.wBits (Max.max 0 (a - b - c - d))) ∧
                    EC2.Operational.entanglementCost ρ = ENNReal.ofReal (EC2.Entropy.wBits (Max.max 0 (a - b - c - d)))
'EC2.Closed.spectral_readback' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 最小值可达

```text
EC2.Operational.optimal_rate : ∀ (ρ : MState (EC2.Q × EC2.Q)),
  IsLeast {R | EC2.Operational.AchievableDilutionRate ρ R} (EC2.Entropy.wBits (EC2.concurrence ρ))
'EC2.Operational.optimal_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 允许可达输出的迹距离闭包

```text
EC2.Operational.limitRate_iff : ∀ (ρ : MState (EC2.Q × EC2.Q)) (R : ℝ),
  EC2.Operational.limitRate ρ R ↔ EC2.Operational.AchievableDilutionRate ρ R
'EC2.Operational.limitRate_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 双容差的最小值

```text
EC2.Operational.twoTolerance_least : ∀ (ρ : MState (EC2.Q × EC2.Q)),
  IsLeast {R | EC2.Operational.twoTolerance ρ R} (EC2.Entropy.wBits (EC2.concurrence ρ)) ∧
    IsLeast {R | EC2.Operational.twoToleranceLimit ρ R} (EC2.Entropy.wBits (EC2.concurrence ρ))
'EC2.Operational.twoTolerance_least' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 根保真度与迹距离的不等式

```text
@EC2.Error.hht25 : ∀ {d : Type} [inst : Fintype d] [inst_1 : DecidableEq d] (ρ σ : MState d),
  EC2.Error.hhtBures ρ σ ^ 2 / 4 = 1 - EC2.Error.rootFidelity ρ σ ∧
    1 - EC2.Error.rootFidelity ρ σ ≤ TrDistance ρ σ ∧
      TrDistance ρ σ ≤ √(1 - EC2.Error.rootFidelity ρ σ ^ 2) ∧
        √(1 - EC2.Error.rootFidelity ρ σ ^ 2) = √(EC2.Error.hhtBures ρ σ ^ 2 / 2 - EC2.Error.hhtBures ρ σ ^ 4 / 16)
'EC2.Error.hht25' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### HHT 的 Bures 约定，含增长的维数

```text
EC2.Error.hht_error_equivalence : ∀ (a : ℕ → Type) [inst : (n : ℕ) → Fintype (a n)]
  [inst_1 : (n : ℕ) → DecidableEq (a n)] (ρ σ : (n : ℕ) → MState (a n)),
  Filter.Tendsto (fun n => TrDistance (ρ n) (σ n)) Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun n => EC2.Error.hhtBures (ρ n) (σ n)) Filter.atTop (nhds 0)
'EC2.Error.hht_error_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 6. 在证明中追踪这些结论

根据[直接依赖边](../evidence/accepted/project-edges.json)计算，本表数字是各根在本项目内的传递依赖常量数（含自身、私有声明和自动生成项；排除项目外常量）。相互重叠，不是论文命题数量。斜线右边为其中的定理常量数。完整名单见[闭包表](../evidence/accepted/selected-project-closure.json)。

| 根（EC2.Closed.） | 常量 / 其中定理 | Hanner 证明 | Wootters 谱证明 | Wootters 形成纠缠证明 | 操作成本上下界 |
|---|---:|:---:|:---:|:---:|:---:|
| `balanced_block_entropy` | 368 / 299 | 是 | 否 | 否 | 否 |
| `general_block_entropy` | 371 / 299 | 是 | 否 | 否 | 否 |
| `fixed_axis_concurrence` | 487 / 389 | 否 | 是 | 否 | 否 |
| `pure_entropy` | 967 / 779 | 是 | 是 | 是 | 否 |
| `strong_superadditivity` | 974 / 786 | 是 | 是 | 是 | 否 |
| `arbitrary_partner_additivity` | 995 / 804 | 是 | 是 | 是 | 否 |
| `formation_tensor_power` | 1020 / 812 | 是 | 是 | 是 | 否 |
| `entanglement_cost_formula` | 1165 / 927 | 是 | 是 | 是 | 是 |
| `operational_regularization` | 1179 / 940 | 是 | 是 | 是 | 是 |
| `spectral_readback` | 1180 / 938 | 是 | 是 | 是 | 是 |

操作成本根的传递依赖中包括真实协议的速率下界和制备上界；它不经过旧的条件成本根，也不需要先调用 HHT 接口。另一个根用同一上、下界和已证张量幂极限反过来证明该接口。表中“否”仅表示没有经过所列声明，不表示假设了对应的数学事实。
