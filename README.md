# Entanglement cost of every two-qubit state

**[Dehao Lin](https://orcid.org/0009-0001-4551-8490)** · School of Physics, Sun Yat-sen University

[Paper (PDF)](manuscript/EC2_PROOF.pdf) · [TeX source](manuscript/EC2_PROOF.tex) · [Zenodo](https://doi.org/10.5281/zenodo.24399843)

How many Bell pairs per copy are needed to prepare a two-qubit state $\rho$ by local operations and classical communication? In the limit of vanishing trace-distance error, the cost is

$$
E_C(\rho)=E_F(\rho)=h_2\!\left(\frac{1+\sqrt{1-C(\rho)^2}}{2}\right),
$$

where $C$ is concurrence and $h_2$ is binary entropy in bits.

The key step is strong superadditivity of entanglement of formation. For any state $\Omega$ of two qubits $A,B$ and finite-dimensional systems $A',B'$,

$$
E_F(\Omega_{AA':BB'})\ge E_F(\Omega_{A:B})+E_F(\Omega_{A':B'}).
$$

On product states this gives additivity with any finite-dimensional bipartite partner. In particular, the entanglement of formation of $n$ copies is exactly $n E_F(\rho)$.

## Lean 4 formalization

The [proof guide](docs/PROOF_GUIDE.md) explains how a choice of spin axes turns an entropy inequality for block matrices into the bound above. The [equation index](docs/CLAIM_MAP.md) links each of the paper's 25 numbered equations to the Lean source.

After `import EC2`, the main results are available in the namespace `EC2.Closed`.

| Paper | Result | Lean declaration |
|---|---|---|
| (1) | Strong superadditivity | [`strong_superadditivity`](EC2/ClosedCore.lean#L69) |
| (2) | Additivity with an arbitrary partner | [`arbitrary_partner_additivity`](EC2/ClosedCore.lean#L74) |
| (3) | All positive tensor powers | [`formation_tensor_power`](EC2/ClosedCore.lean#L83) |
| (4) | Bell-pair dilution cost | [`entanglement_cost_formula`](EC2/Closed.lean#L11) |
| Lemma 1, (5) | Balanced block entropy | [`balanced_block_entropy`](EC2/ClosedCore.lean#L23) |
| Lemma 2, (13) | Concurrence at fixed marginal axes | [`fixed_axis_concurrence`](EC2/ClosedCore.lean#L49) |

The development proves the [rectangular Schatten–Hanner inequality](EC2/HRect.lean#L93) and [Wootters' formulas](EC2/Wootters.lean). It derives the cost from [finite adaptive LOCC protocols](EC2/ConsequencesLOCC.lean) and proves the [regularization identity for two-qubit states](EC2/Closed.lean#L7).

[Theorem statements and axioms](docs/ROOT_READBACK.md) · [Build and kernel replay](docs/VERIFICATION.md) · [Declaration index](docs/DECLARATIONS.tsv)

## Authorship and licenses

Dehao Lin used OpenAI's ChatGPT to develop and check the arguments, formalize the results in Lean and prepare the manuscript.

The paper and documentation are licensed under [CC BY 4.0](LICENSE-CONTENT.md). The Lean code and scripts use the [MIT License](LICENSE).
