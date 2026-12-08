# Superlinear lower bounds for CNOT synthesis

This Lean project accompanies the manuscript. The CNOT synthesis statements are in [Challenge.lean](Challenge.lean), their proofs are collected in [Solution.lean](Solution.lean), and [comparator.json](comparator.json) lists the corresponding Lean Comparator declarations. [Manuscript](../superlinear-cnot-bounds.tex)

The project pins Lean 4.34.1 in [lean-toolchain](lean-toolchain) and uses the same Mathlib revision and dependency pins as the OpenAI submodule. From this directory, with Elan installed, run

```sh
lake exe cache get
lake build
```

Use the standalone [Lean Comparator at `fd5d5bc`](https://github.com/leanprover/comparator/tree/fd5d5bc) with [`lean4export` at `v4.34.0`](https://github.com/leanprover/lean4export/releases/tag/v4.34.0) and `landrun`. With those binaries on `PATH`, run the check under Comparator's documented sandbox setup.

```sh
systemd-run --user --pipe --wait --collect --property=RestrictAddressFamilies=~AF_UNIX \
  --working-directory="$PWD" -E PATH lake env comparator comparator.json
```

[Statement.lean](Statement.lean) defines the circuit models. An XOR program retains all previous wires and charges one gate per sum. The circuit models have full connectivity and use the same fixed wires as the target matrix. The Clifford model uses the binary Pauli tableau convention from the earlier *Clifford permutations* formalization (`CliffordPermutations.Tableau`). Following the sign correction used in `CliffordSynthesis.FullSynthesisSigned`, the `signed_clifford_iff` theorem proves that local Paulis can correct the generator signs for any choice of sign updates that respect Pauli conjugation. [Signs.lean](Superlinear/Signs.lean)

| Manuscript result | Lean development |
| --- | --- |
| Theorem 1.1 and Proposition 4.1 | One XOR per in-place CNOT and four per Clifford CNOT. Local gates reuse the three stored forms. The gate-budget comparisons also give the inequalities between the exact minima. |
| Proposition 2.1 and Corollary 4.2 | The Fourier matrix over the four-element field, its binary multiplication blocks, an explicit inverse, and the field reduction with one extra weighted gate per output pair. The resulting bounds use the wire count `2 * 3^k`. |
| Theorem 1.1 and Sections 4–5 | The subset zeta matrix is an involution. An explicit CNOT list uses `k * 2^k / 2` gates. A restriction of the identity-padded matrix gives the lower bound at every sufficiently large width. |
| Section 5 | The exact cardinality of `GL(n,2)` and a count of the XOR descriptions obtained from Clifford circuits give an unconditional worst-case lower bound, including an exponentially small fraction of targets below the displayed budget. |

The default headline statements for the Fourier and subset-zeta families share one additive lower-bound input.

- `FourierAdditiveLowerBound` is the forward-transform lower bound from Theorem 1.1, specialized to the four-element field and the group of order `3^k`. The polynomial-basis field, the primitive root, and the group order in the field are checked in Lean. [Fourier formalization scope](https://github.com/openai/math/blob/main/lean/docs/379.md#finite-fourier-transforms)
- `zeta_additive_from_fourier` derives `ZetaAdditiveLowerBound` using Zhao's Proposition 5.2. The proof factors the ternary Fourier kernel over the four-element field, groups the tensor shears into blocks by active-axis mask, and schedules each rank's padded batches using weighted circuits lifted from the binary subset-zeta circuit. [ZetaFromFourier.lean](Superlinear/ZetaFromFourier.lean) · [Zhao’s note](https://doi.org/10.5281/zenodo.24544731)
- `PMHLinearUpperBound` is the cited CNOT-only worst-case upper bound. The worst-case lower bound and the bound on the fraction of cheap targets are unconditional. [Patel, Markov and Hayes](https://arxiv.org/abs/quant-ph/0302002)

## OpenAI Fourier proof integration

The OpenAI sources are pinned as a Git submodule at `vendor/openai-math`. The setup script stages the Fourier lower-bound and trivalent-network import graphs with symlinks, retrieves the three libraries the Fourier proof reaches, and applies their Lean 4.34.1 compatibility patches from the pinned submodule.

From the repository root, initialize the submodule if needed. Then run the targets that import the upstream proof from `lean/`.

```sh
git submodule update --init --filter=blob:none
cd lean
./scripts/setup-openai-deps.sh
lake build OpenAISolution OpenAIChallenge
systemd-run --user --pipe --wait --collect --property=RestrictAddressFamilies=~AF_UNIX \
  --working-directory="$PWD" -E PATH lake env comparator comparator.openai.json
```

[FourierCircuitBridge.lean](Superlinear/FourierCircuitBridge.lean) translates the weighted programs into OpenAI's register-indexed model at the same gate count. [FourierUpstream.lean](Superlinear/FourierUpstream.lean) identifies our matrix with the character table and specializes the upstream estimate. [FourierImported.lean](Superlinear/FourierImported.lean) connects this adapter to `uniformFourierBorderLower` for the six unconditional Fourier and subset-zeta statements in [comparator.openai.json](comparator.openai.json).

## Exact quantum lower bounds

[QuantumChallenge.lean](QuantumChallenge.lean) states the exact lower bounds for distinctness, sorting, distinct-word counting, and graph acyclicity. It also states the coherent-oracle consequence and the CNOT count consequences for libraries in which CNOT is the sole multiqubit primitive. Each theorem takes the manuscript's one-list volume hypothesis over finite fields as an explicit premise in OpenAI's `Realizes` model. [QuantumStatement.lean](Superlinear/QuantumStatement.lean)

[QuantumDistinctness.lean](Superlinear/QuantumDistinctness.lean) removes unused ancillas, compresses single-qubit layers, and realizes the doubled acceptance probability by a network with linear volume in the input size and multiqubit-gate count. It specializes the fixed gate library's coefficient ring to a finite field and uses a uniform trivalent replacement for every table. The other proofs append a reversible adjacent-word tester, read the highest count bit, or prepare the root/position/value edges with only single-qubit flips. The acyclicity bound covers bipartite graphs promised to be trees on the occurring labels or to contain a four-cycle. [QuantumSorting.lean](Superlinear/QuantumSorting.lean) · [QuantumAcyclicity.lean](Superlinear/QuantumAcyclicity.lean)

With the submodule initialized and Mathlib cached, the quantum check stages only eight OpenAI network modules.

```sh
./scripts/stage-openai-source.py --quantum-only
lake build QuantumChallenge QuantumSolution
systemd-run --user --pipe --wait --collect --property=RestrictAddressFamilies=~AF_UNIX \
  --working-directory="$PWD" -E PATH lake env comparator comparator.quantum.json
```

The upstream quantum targets specialize OpenAI's `BatchDescent.manyList` proof to one list and use it to discharge the volume premise. [Upstream theorem](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/LinearAlgebra/MatrixExponent/BatchDescent/Hard.lean) · [Lean adapter](Superlinear/QuantumImported.lean) · [Challenge statements](OpenAIQuantumChallenge.lean)

```sh
./scripts/stage-openai-source.py --quantum-proof
lake build OpenAIQuantumChallenge OpenAIQuantumSolution
systemd-run --user --pipe --wait --collect --property=RestrictAddressFamilies=~AF_UNIX \
  --working-directory="$PWD" -E PATH lake env comparator comparator.openai-quantum.json
```

