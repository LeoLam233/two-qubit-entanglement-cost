# Building and checking the Lean proofs

[Equation index](CLAIM_MAP.md) · [Theorem statements and axioms](ROOT_READBACK.md) · [Recorded run](../evidence/accepted/result.json)

## Inspect a theorem

From the repository root, use Python 3.10 or later to look up a declaration by name. The output gives its source location, statement and transitive axioms. The optional flags expand the type and list the project dependencies.

```sh
python3 scripts/lookup_theorem.py EC2.Closed.strong_superadditivity
python3 scripts/lookup_theorem.py EC2.Closed.entanglement_cost_formula --explicit --deps
```

The [declaration index](DECLARATIONS.tsv) locates all 1,392 theorem constants in the [kernel type listing](../evidence/all-theorems/AllKernelTypes.log). Of these, 905 correspond to explicit theorem or lemma declarations in the source. The index links the remaining generated declarations to their modules.

## Check the recorded results offline

Run these commands in a clean checkout. They verify the file manifest, the original source archive, the compiled source hashes, the recorded types, the axiom lists and the dependency graph.

```sh
sha256sum -c SHA256SUMS.txt --quiet
python3 scripts/check_release.py
```

The [archive metadata](../provenance/opening.json) identifies the source revision and Git tree. The current TeX and PDF are checked against [SHA256SUMS.txt](../SHA256SUMS.txt). The check also matches the paper to the hashes from the recorded build and verifies the equation and source links in the [index](CLAIM_MAP.md).

## Rebuild and replay the kernel

Use Linux x86-64 with Bash, Python 3.10 or later, curl and a filesystem that supports symbolic links. Allow at least 10 GiB of free space in addition to the toolchain. For a hosted run, select **Run workflow** on [Lean proof replay](https://github.com/LeoLam233/two-qubit-entanglement-cost/actions/workflows/lean-replay-20261218.yml).

The project pins [Lean 4.35.0](../lean-toolchain), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and [Physlib](https://github.com/leanprover-community/physlib/tree/1eefcc45aa0d864b8c742e72de5d975b3ee3b15e). All package revisions and source digests are in the [Lake manifest](../lake-manifest.json) and [source lock](../provenance/sources.lock). With Elan installed, run the following at the repository root.

```sh
elan toolchain install "$(cat lean-toolchain)"
export PATH="$(lean --print-prefix)/bin:$PATH"
lean --version
lake --version
command -v leanchecker leantar
```

Alternatively, put the official toolchain's `bin` directory first on `PATH`. The [archive digest](../provenance/toolchain.sha256) and [binary digests](../provenance/toolchain-binaries.sha256) identify the Linux release.

Choose a new work directory. The following command fetches the pinned sources and Mathlib cache, compiles the project and its Physlib imports, checks the declarations and runs `leanchecker --fresh -v EC2`.

```sh
work=../EC2-clean-check
bash scripts/bootstrap.sh --jobs 2 --work "$work"
```

The build checks four files per cached module against the [artifact lock](../provenance/artifacts.lock.json). It compiles 129 EC2 modules and 52 Physlib modules in an empty output directory. The import closure of the root contains 127 project modules. The build also runs the two standalone axiom checks. Use `--jobs 1` to reduce memory use or `--download-jobs 3` to reduce simultaneous downloads.

A successful run writes `logs/result.json` with `exit` equal to zero. Inspect `logs/build.log`, `logs/modules/` and `logs/leanchecker-fresh.log` in the work directory for the individual commands and exit codes.

### Additional checks

With the same work directory, run each of these once.

```sh
python3 scripts/check_cache_keys.py --stage "$work/deps" --inputs "$work/logs/inputs.json"
python3 scripts/read_primitives.py --work "$work"
python3 scripts/read_all_theorems.py --work "$work"
python3 scripts/check_contracts.py --work "$work"
```

- **Cache keys.** Recompute the 3,777 archive keys from the pinned sources and compare the Physlib inputs with the build log.
- **Definitions and types.** Expand the [physical definitions](../evidence/supplemental/PrimitiveReadback.log) and print the [types selected by the public-name filter](../evidence/supplemental/AllExplicit.log).
- **All theorems.** Enumerate theorem constants by module of origin and collect their explicit types and transitive axioms, including private and generated declarations.
- **Physical statements.** Lean checks 25 [handwritten types](../scripts/PhysicalContracts.lean) against the corresponding declarations. For each type the script also changes one condition or expression and requires a type mismatch. See the [type checks](../evidence/contracts/PhysicalContracts.log) and [negative controls](../evidence/contracts/negative-controls.json).

### Reuse a local dependency cache

To repeat a build offline with the same toolchain, point `--stage` at the previous run's `deps` directory. Use a fresh output directory and pass the same stage to the additional checks.

```sh
stage=../EC2-clean-check/deps
work=../EC2-replay
bash scripts/bootstrap.sh --jobs 2 --work "$work" --stage "$stage"
python3 scripts/check_cache_keys.py --stage "$stage" --inputs "$work/logs/inputs.json"
python3 scripts/read_primitives.py --work "$work" --stage "$stage"
python3 scripts/read_all_theorems.py --work "$work" --stage "$stage"
python3 scripts/check_contracts.py --work "$work" --stage "$stage"
```

The stage contains source archives under `downloads/` and the checked cache under `packages/`. Each run extracts Physlib from its source archive and recompiles it with EC2.

## Reading the evidence

| Question | Files |
|---|---|
| Which sources and tools ran? | [Inputs](../evidence/accepted/inputs.json), [verification inputs](../evidence/accepted/audit-inputs.json), [build](../evidence/accepted/build.log), [kernel replay](../evidence/accepted/leanchecker-fresh.log) |
| What do the main declarations say? | [132 selected statements](../evidence/accepted/Statements.log), [explicit arguments](../evidence/accepted/Explicit.log), [definitions](../evidence/accepted/Definitions.log) |
| Which proofs does a result use? | [Direct dependencies](../evidence/accepted/project-edges.json), [transitive dependencies for the selected statements](../evidence/accepted/selected-project-closure.json) |
| Which axioms occur? | [Selected declarations](../evidence/accepted/root-axioms.json), [all theorem constants](../evidence/all-theorems/theorem-index.json), [dependency traversal](../evidence/accepted/KernelAudit.log) |

The recorded transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. The [dependency traversal](../verification/KernelAudit.lean) starts from every safe project declaration. It also identifies five compiler-generated recursion helpers outside that dependency graph.
