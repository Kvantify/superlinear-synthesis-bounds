# Superlinear lower bounds for quantum circuits

Recent work [by OpenAI](https://github.com/openai/math/blob/main/history.md#november-24-2026) and follow-up digestion by Tomar, Weis, Williams, and Zamir, showed the existence of problems requiring a superlinear number of gates in Boolean circuits; in particular, superlinear lower bounds were shown for element distinctness.

Here, we use these results to reach similar conclusions for problems about quantum circuit synthesis.

## Superlinear lower bounds for CNOT and Clifford synthesis

Say that you are given a binary invertible matrix $A \in \mathrm{GL}_n(\mathbb{F}_2)$; what is the smallest number of row additions, $d(A)$, that you need to reduce that matrix to the identity? And what do “hard” instances look like? One can show that permutation matrices require up to $3(n-1)$ moves, and up until now, the strongest lower bounds for explicit families of operators were of the form $4n - o(n)$. This is still linear in $n$, and Wigderson, via Gowers [0], asked whether it is possible to find a family requiring a superlinear number of moves.

In terms of circuits, each row addition corresponds to applying a CNOT gate from one qubit wire to another. In this context, the binary invertible matrices are often referred to as linear reversible operators. In this case, and in the slightly more general case of stabilizer circuits, the question of whether superlinear lower bounds exist was also pointed out by Aaronson and Gottesman [1].

Building on the results for Boolean circuits, we show that there exist explicit families of linear reversible operators for which there are superlinear lower bounds on the number of CNOT gates necessary to synthesize CNOT circuits for them, and that the same holds when single-qubit Clifford gates are allowed, thus answering open questions by Aaronson, Gottesman, Gowers, and Wigderson. Concretely, we get $\Omega(n \sqrt{\log n})$ bounds for exact ancilla-free synthesis of subset-zeta and binary Fourier families.

## Superlinear bounds for general quantum circuits

Moreover, we show that the claim for element distinctness itself translates to quantum circuits by showing that for any fixed finite gate set, a quantum circuit solving the problem exactly will require a number of multi-qubit gates that is superlinear in $N = 2w 2^w$ for a list of $2^w$ words of length $2w$. An immediate consequence is that the same is true for sorting.

## Structure

The folder `lean` contains Lean formalisations. As we build on top of the November 24 OpenAI results, the Lean code for those results are vendored here as a Git submodule. The folder `note` contains a mostly human-readable document; a clean write-up is underway.


## References

- [0] W. T. Gowers, “Rough Structure and Classification,” *Geometric and Functional Analysis*, GAFA 2000 Special Volume, Part I (2000), pp. 79–117. See p. 108 for Wigderson’s question. [Springer reprint](https://link.springer.com/chapter/10.1007/978-3-0346-0422-2_4)
- [1] Scott Aaronson and Daniel Gottesman, “Improved Simulation of Stabilizer Circuits,” *Physical Review A* **70**, 052328 (2004). See § VIII, open problem (6). [Journal article](https://doi.org/10.1103/PhysRevA.70.052328) · [arXiv](https://arxiv.org/abs/quant-ph/0406196)
