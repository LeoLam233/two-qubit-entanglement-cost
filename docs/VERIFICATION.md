# Lean statements and verification

## Toolchain and dependencies

- Lean: `leanprover/lean4:v4.35.0` (`lean-toolchain`).
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Physlib: `1eefcc45aa0d864b8c742e72de5d975b3ee3b15e`.
- The transitive dependency graph is pinned in `lake-manifest.json`.

The [verification commands](../README.md#lean-verification) build the project and run [Statements.lean](../verification/Statements.lean). On 20 October 2026, three clean builds completed successfully with 3,896 jobs each. The statement checks also passed.

## Theorems

| Declaration | Scope |
| --- | --- |
| `EC2.balanced_complex_rectangular_block_entropy` | Arbitrary finite complex rectangular block matrices satisfying the manuscript's exact normalization and balancing equations, including zero-mass endpoints. |
| `EC2.fixed_axis_concurrence` | Every two-qubit mixed state and every admissible pair of marginal axes, including zero marginal Bloch vectors. |
| `EC2.strong_superadditivity` | Every mixed state on `AA':BB'` with qubits `A,B` and arbitrary nonempty finite-dimensional auxiliary systems `A',B'`. |
| `EC2.arbitrary_partner_additivity` | Every two-qubit state with every finite-dimensional bipartite partner. |
| `EC2.formation_tensor_power` | Every positive natural tensor exponent. |
| `EC2.entanglement_cost_formula` | Bell-pair dilution rate under finite-round adaptive LOCC and vanishing trace-distance error. |

`EC2.entanglement_cost_finite` and `EC2.entanglement_cost_real_formula` supply finiteness and the real-valued cost formula.

## Inputs from the literature

The first three inputs appear in the strong superadditivity theorem. The fourth enters the proof of the operational cost formula.

- `EC2.Entropy.RectangularHanner` / `EC2.Literature.ComplexRectangularHanner`: complex rectangular Schatten–Hanner inequality for real exponent at least two.
- `EC2.Literature.WoottersFormation`: relation between entanglement of formation and concurrence for arbitrary two-qubit states.
- `EC2.ConcurrenceReduction.WoottersSpectralFormula`: spectral formula for two-qubit concurrence.
- `EC2.Operational.HHTRegularization`: asymptotic operational formation cost as regularized entanglement of formation.

## Proofs in Lean

- The low-rank argument derives the concurrence bound using a product vector in the kernel and a Gram matrix.
- The zero-coherence face uses an explicit product-state decomposition.
- The extension to all ranks uses extreme points and continuity.

The unbalanced variant in Eq. (12) has no separate Lean declaration. None of the six proofs above uses it.
