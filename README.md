# Entanglement cost of every two-qubit state

**Dehao Lin**  
School of Physics, Sun Yat-sen University, Guangzhou, China  
[lindh9@mail2.sysu.edu.cn](mailto:lindh9@mail2.sysu.edu.cn)

[Paper (PDF)](manuscript/EC2_PROOF.pdf) · [LaTeX source](manuscript/EC2_PROOF.tex) · [Lean statements](EC2/Targets.lean) · [Zenodo](https://doi.org/10.5281/zenodo.24399843)

## Strong superadditivity of entanglement of formation

For every state $\Omega_{AA'BB'}$ with $A$ and $B$ qubits and arbitrary finite-dimensional $A'$ and $B'$, we have

$$
E_F(\Omega_{AA':BB'})\;\ge\;E_F(\Omega_{A:B})+E_F(\Omega_{A':B'}).
$$

Consequently, for any two-qubit state $\rho$ and any finite-dimensional bipartite state $\sigma$,

$$
E_F(\rho\otimes\sigma)=E_F(\rho)+E_F(\sigma),
\qquad
E_F(\rho^{\otimes n})=n\,W(C(\rho)),
\qquad
E_C(\rho)=W(C(\rho)),
$$

where $C$ is the two-qubit concurrence and $W(c)=h_2((1+\sqrt{1-c^2})/2)$.

## Lean formalization

The Lean 4 proofs use Mathlib and Physlib for finite-dimensional complex quantum states. The strong superadditivity theorem takes the complex Schatten–Hanner inequality and Wootters’ formulas for concurrence and entanglement of formation as explicit hypotheses. The operational cost formula also uses the regularization theorem of Hayden, Horodecki and Terhal. The [verification notes](docs/VERIFICATION.md) give the precise statements and explain how the proofs relate to the paper.

| Mathematical statement | Lean declaration |
| --- | --- |
| Balanced rectangular block entropy, manuscript Eq. (5) | `EC2.balanced_complex_rectangular_block_entropy` |
| Fixed-axis transverse concurrence bound, Eq. (13) | `EC2.fixed_axis_concurrence` |
| Strong superadditivity, Eq. (1) | `EC2.strong_superadditivity` |
| Additivity with arbitrary finite-dimensional partner, Eq. (2) | `EC2.arbitrary_partner_additivity` |
| Every positive finite tensor power, Eq. (3) | `EC2.formation_tensor_power` |
| Operational entanglement cost, Eq. (4) | `EC2.entanglement_cost_formula` |

The proofs of the block entropy and concurrence bounds are in [BlockEntropy.lean](EC2/BlockEntropy.lean) and [ConcurrenceFull.lean](EC2/ConcurrenceFull.lean). [Statements.lean](verification/Statements.lean) prints the theorem types and their axiom dependencies.

## Lean verification

With [Elan](https://github.com/leanprover/elan), Bash and Python 3 installed, run the following command at the repository root.

```sh
bash scripts/bootstrap.sh
```

The script fetches the dependencies for Lean 4.35.0 and runs a clean build and the statement checks. With the dependencies already installed, run `python3 scripts/verify.py --clean` to repeat the checks. Logs and verification records are written to `evidence/`.

## Primary mathematical sources

1. W. K. Wootters, *Entanglement of Formation of an Arbitrary State of Two Qubits*, Physical Review Letters **80**, 2245–2248 (1998). [arXiv:quant-ph/9709029](https://arxiv.org/abs/quant-ph/9709029).
2. O. Heinävaara, *Tracial joint spectral measures*, Inventiones mathematicae **239**, 505–526 (2025). [arXiv:2310.03227](https://arxiv.org/abs/2310.03227).
3. P. M. Hayden, M. Horodecki and B. M. Terhal, *The asymptotic entanglement cost of preparing a quantum state*, Journal of Physics A **34**, 6891–6898 (2001). [arXiv:quant-ph/0008134](https://arxiv.org/abs/quant-ph/0008134).

## Archive and licenses

The [Zenodo record](https://doi.org/10.5281/zenodo.24399843) contains the preprint and its sources at [commit `dbb1882`](https://github.com/LeoLam233/two-qubit-entanglement-cost/tree/dbb1882d6414adc0c0624d6fa2622a1f5ac833bb). [Citation metadata](CITATION.cff) · [File checksums](SHA256SUMS.txt)

The original Lean source and project scripts are licensed under the
[MIT License](LICENSE). The original manuscript and project-authored
documentation are licensed under
[Creative Commons Attribution 4.0 International](LICENSE-CONTENT.md).
Third-party dependencies and their own materials remain under their respective licenses.
