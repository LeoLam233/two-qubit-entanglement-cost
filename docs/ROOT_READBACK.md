# Lean statements and axioms

[Equation index](CLAIM_MAP.md) · [Proof guide](PROOF_GUIDE.md) · [Reproducing the checks](VERIFICATION.md)

These excerpts come from the [theorem statements](../evidence/accepted/Statements.log) and [definitions](../evidence/accepted/Definitions.log) printed by Lean. The [expanded types](../evidence/accepted/Explicit.log) show arguments suppressed by the default printer. Use the [declaration index](DECLARATIONS.tsv) to locate any theorem in the [complete type and axiom listing](../evidence/all-theorems/AllKernelTypes.log).

## Main theorem

### (1) Strong superadditivity for mixed states

```text
@EC2.Closed.strong_superadditivity : ∀ {a b : Type} [inst : Fintype a] [inst_1 : Fintype b] [inst_2 : DecidableEq a]
  [inst_3 : DecidableEq b] [inst_4 : Nonempty a] [inst_5 : Nonempty b] (Ω : MState ((EC2.Q × a) × EC2.Q × b)),
  EC2.formationBits (EC2.marginalAB Ω) + EC2.formationBits (EC2.marginalAux Ω) ≤ EC2.formationBits Ω
'EC2.Closed.strong_superadditivity' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### (2) Additivity with an arbitrary bipartite partner

```text
@EC2.Closed.arbitrary_partner_additivity : ∀ {a b : Type} [inst : Fintype a] [inst_1 : Fintype b]
  [inst_2 : DecidableEq a] [inst_3 : DecidableEq b] [inst_4 : Nonempty a] [inst_5 : Nonempty b]
  (ρ : MState (EC2.Q × EC2.Q)) (σ : MState (a × b)),
  EC2.formationBits (EC2.partnerProduct ρ σ) = EC2.formationBits ρ + EC2.formationBits σ
'EC2.Closed.arbitrary_partner_additivity' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### (3) Positive tensor powers

```text
EC2.Closed.formation_tensor_power : ∀ (ρ : MState (EC2.Q × EC2.Q)) (n : ℕ) (hn : 0 < n),
  EC2.formationBits (EC2.qubitTensorPower ρ n hn) = ↑n * EC2.Entropy.wBits (EC2.concurrence ρ)
'EC2.Closed.formation_tensor_power' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### (4) Operational cost

```text
EC2.Closed.entanglement_cost_formula : ∀ (ρ : MState (EC2.Q × EC2.Q)),
  EC2.Operational.entanglementCost ρ = ENNReal.ofReal (EC2.Entropy.wBits (EC2.concurrence ρ))
'EC2.Closed.entanglement_cost_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Finiteness of the cost

```text
EC2.Closed.entanglement_cost_finite : ∀ (ρ : MState (EC2.Q × EC2.Q)), EC2.Operational.entanglementCost ρ ≠ ⊤
'EC2.Closed.entanglement_cost_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Real-valued formula

```text
EC2.Closed.entanglement_cost_real_formula : ∀ (ρ : MState (EC2.Q × EC2.Q)),
  (EC2.Operational.entanglementCost ρ).toReal = EC2.Entropy.wBits (EC2.concurrence ρ)
'EC2.Closed.entanglement_cost_real_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Block entropy, concurrence and pure extensions

### Lemma 1, equation (5)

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

### General block weights, equation (12)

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

### Lemma 2, equation (13)

```text
EC2.Closed.fixed_axis_concurrence : ∀ (ρ : MState (EC2.Q × EC2.Q)) (n m : EC2.ConcurrenceGeometry.Vec3),
  EC2.IsMarginalAxis (EC2.marginalBlochA ρ) n →
    EC2.IsMarginalAxis (EC2.marginalBlochB ρ) m → EC2.concurrence ρ ≤ EC2.transverseBound ρ n m
'EC2.Closed.fixed_axis_concurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Pure extensions, equation (25)

```text
@EC2.Closed.pure_entropy : ∀ {a b : Type} [inst : Fintype a] [inst_1 : Fintype b] [inst_2 : DecidableEq a]
  [inst_3 : DecidableEq b] [inst_4 : Nonempty a] [inst_5 : Nonempty b] (ψ : Ket ((EC2.Q × a) × EC2.Q × b)),
  EC2.formationBits (EC2.marginalAB (MState.pure ψ)) + EC2.formationBits (EC2.marginalAux (MState.pure ψ)) ≤
    EC2.entropyBits (MState.pure ψ).traceRight
'EC2.Closed.pure_entropy' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## States, subsystems and convex roofs

### Characterization of density matrices

```text
@EC2.Closed.density_iff : ∀ {d : Type} [inst : Fintype d] [inst_1 : DecidableEq d] (X : Matrix d d ℂ),
  (∃ ρ, ρ.m = X) ↔ X.PosSemidef ∧ X.trace = 1
'EC2.Closed.density_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Entanglement of formation as an infimum

```text
@EC2.Closed.formation_inf : ∀ {a b : Type} [inst : Fintype a] [inst_1 : Fintype b] [inst_2 : DecidableEq a]
  [inst_3 : DecidableEq b] [inst_4 : Nonempty a] [inst_5 : Nonempty b] (ρ : MState (a × b)),
  IsGLB
    {r | ∃ ι x e, Ensemble.mix ↑e = ρ ∧ r = ∑ i, ↑(e.distr i) * EC2.entropyBits (MState.pure (e.states i)).traceRight}
    (EC2.formationBits ρ)
'EC2.Closed.formation_inf' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Partial trace onto the qubits

```text
@EC2.Closed.physical_AB : ∀ {a b : Type} [inst : Fintype a] [inst_1 : Fintype b] [inst_2 : DecidableEq a]
  [inst_3 : DecidableEq b] (Ω : MState ((EC2.Q × a) × EC2.Q × b)) (i j : EC2.Q × EC2.Q),
  (EC2.marginalAB Ω).m i j = ∑ p, Ω.m ((i.1, p.1), i.2, p.2) ((j.1, p.1), j.2, p.2)
'EC2.Closed.physical_AB' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Partial trace onto the auxiliary systems

```text
@EC2.Closed.physical_aux : ∀ {a b : Type} [inst : Fintype a] [inst_1 : Fintype b] [inst_2 : DecidableEq a]
  [inst_3 : DecidableEq b] (Ω : MState ((EC2.Q × a) × EC2.Q × b)) (i j : a × b),
  (EC2.marginalAux Ω).m i j = ∑ p, Ω.m ((p.1, i.1), p.2, i.2) ((p.1, j.1), p.2, j.2)
'EC2.Closed.physical_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Matrix entries of the regrouped product

```text
@EC2.Closed.physical_product : ∀ {a b : Type} [inst : Fintype a] [inst_1 : Fintype b] [inst_2 : DecidableEq a]
  [inst_3 : DecidableEq b] (ρ : MState (EC2.Q × EC2.Q)) (σ : MState (a × b)) (i j : (EC2.Q × a) × EC2.Q × b),
  (EC2.partnerProduct ρ σ).m i j = ρ.m (i.1.1, i.2.1) (j.1.1, j.2.1) * σ.m (i.1.2, i.2.2) (j.1.2, j.2.2)
'EC2.Closed.physical_product' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reconstruction in the Pauli basis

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

### Finite decomposition into extreme points and the convexity bound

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

## Schatten–Hanner, Wootters and regularization

### Rectangular Schatten–Hanner inequality

```text
@EC2.Closed.hanner : ∀ {r s : Type} [inst : Fintype r] [inst_1 : Fintype s] [inst_2 : DecidableEq r] [DecidableEq s]
  (X Y : Matrix r s ℂ) (q : ℝ),
  2 ≤ q →
    EC2.Entropy.rectSchattenNorm (X + Y) q ^ q + EC2.Entropy.rectSchattenNorm (X - Y) q ^ q ≤
      (EC2.Entropy.rectSchattenNorm X q + EC2.Entropy.rectSchattenNorm Y q) ^ q +
        |EC2.Entropy.rectSchattenNorm X q - EC2.Entropy.rectSchattenNorm Y q| ^ q
'EC2.Closed.hanner' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Quantification over matrix dimensions

```text
EC2.complex_rectangular_hanner : EC2.Literature.ComplexRectangularHanner
'EC2.complex_rectangular_hanner' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Spectral formula for concurrence

```text
EC2.wootters_spectral : EC2.ConcurrenceReduction.WoottersSpectralFormula
'EC2.wootters_spectral' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Formula for entanglement of formation

```text
EC2.wootters_formation : EC2.Literature.WoottersFormation
'EC2.wootters_formation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Characteristic polynomial of the spin-flip product with multiplicities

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

### Uniqueness of the ordered roots

```text
EC2.Closed.roots_unique : ∀ (ρ : MState (EC2.Q × EC2.Q)),
  ∃! d,
    (∀ (i : Fin 4), 0 ≤ d i) ∧
      Antitone d ∧
        (EC2.twoQubitMatrix ρ * EC2.physicalFlip ρ).charpoly = ∏ i, (Polynomial.X - Polynomial.C (↑(d i) ^ 2))
'EC2.Closed.roots_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Limit of formation per copy

```text
EC2.Closed.regularized_limit : ∀ (ρ : MState (EC2.Q × EC2.Q)),
  Filter.Tendsto (fun n => EC2.formationBits (EC2.qubitTensorPowerSucc ρ n) / ↑(n + 1)) Filter.atTop
    (nhds (EC2.formationBits ρ))
'EC2.Closed.regularized_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Two-qubit regularization theorem

```text
EC2.Closed.operational_regularization : EC2.Operational.HHTRegularization
'EC2.Closed.operational_regularization' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Definitions of the propositions used above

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

## Rates and error criteria

### Minimum rate and cost from the spin-flip spectrum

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

### Attainment of the minimum rate

```text
EC2.Operational.optimal_rate : ∀ (ρ : MState (EC2.Q × EC2.Q)),
  IsLeast {R | EC2.Operational.AchievableDilutionRate ρ R} (EC2.Entropy.wBits (EC2.concurrence ρ))
'EC2.Operational.optimal_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Trace-distance closure of finite-protocol outputs

```text
EC2.Operational.limitRate_iff : ∀ (ρ : MState (EC2.Q × EC2.Q)) (R : ℝ),
  EC2.Operational.limitRate ρ R ↔ EC2.Operational.AchievableDilutionRate ρ R
'EC2.Operational.limitRate_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Separate rate and error tolerances

```text
EC2.Operational.twoTolerance_least : ∀ (ρ : MState (EC2.Q × EC2.Q)),
  IsLeast {R | EC2.Operational.twoTolerance ρ R} (EC2.Entropy.wBits (EC2.concurrence ρ)) ∧
    IsLeast {R | EC2.Operational.twoToleranceLimit ρ R} (EC2.Entropy.wBits (EC2.concurrence ρ))
'EC2.Operational.twoTolerance_least' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Root fidelity and trace distance

```text
@EC2.Error.hht25 : ∀ {d : Type} [inst : Fintype d] [inst_1 : DecidableEq d] (ρ σ : MState d),
  EC2.Error.hhtBures ρ σ ^ 2 / 4 = 1 - EC2.Error.rootFidelity ρ σ ∧
    1 - EC2.Error.rootFidelity ρ σ ≤ TrDistance ρ σ ∧
      TrDistance ρ σ ≤ √(1 - EC2.Error.rootFidelity ρ σ ^ 2) ∧
        √(1 - EC2.Error.rootFidelity ρ σ ^ 2) = √(EC2.Error.hhtBures ρ σ ^ 2 / 2 - EC2.Error.hhtBures ρ σ ^ 4 / 16)
'EC2.Error.hht25' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Bures convention of Hayden, Horodecki and Terhal in varying dimensions

```text
EC2.Error.hht_error_equivalence : ∀ (a : ℕ → Type) [inst : (n : ℕ) → Fintype (a n)]
  [inst_1 : (n : ℕ) → DecidableEq (a n)] (ρ σ : (n : ℕ) → MState (a n)),
  Filter.Tendsto (fun n => TrDistance (ρ n) (σ n)) Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun n => EC2.Error.hhtBures (ρ n) (σ n)) Filter.atTop (nhds 0)
'EC2.Error.hht_error_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Dependencies of the main results

Each column records whether the indicated proof occurs in the [transitive dependencies](../evidence/accepted/selected-project-closure.json) of the given declaration. The rates column tracks both the [converse](../EC2/AConverse.lean#L39) and [achievability](../EC2/ADirect.lean#L68).

| Declaration in `EC2.Closed` | Hanner | Wootters spectral formula | Wootters formation formula | Rate bounds |
|---|:---:|:---:|:---:|:---:|
| `balanced_block_entropy` | Yes | — | — | — |
| `general_block_entropy` | Yes | — | — | — |
| `fixed_axis_concurrence` | — | Yes | — | — |
| `pure_entropy` | Yes | Yes | Yes | — |
| `strong_superadditivity` | Yes | Yes | Yes | — |
| `arbitrary_partner_additivity` | Yes | Yes | Yes | — |
| `formation_tensor_power` | Yes | Yes | Yes | — |
| `entanglement_cost_formula` | Yes | Yes | Yes | Yes |
| `operational_regularization` | Yes | Yes | Yes | Yes |
| `spectral_readback` | Yes | Yes | Yes | Yes |

The [operational argument](../EC2/ACost.lean) first identifies the cost with the one-copy entanglement of formation. The cost formula then uses Wootters' identity. The regularization theorem uses the tensor-power limit instead.
