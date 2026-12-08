# Superlinear lower bounds for quantum circuit synthesis

Recent work [by OpenAI](https://github.com/openai/math/blob/main/history.md#november-24-2026) and follow-up digestion by Tomar, Weis, Williams, and Zamir, showed the existence of problems requiring a superlinear number of gates in Boolean circuits; in particular, superlinear lower bounds were shown for element distinctness.

Here, we use these results to reach similar conclusions for problems about quantum circuit synthesis.

We show that there exist explicit families of linear reversible operators for which there are superlinear lower bounds on the number of CNOT gates necessary to synthesize CNOT circuits for them, and that the same holds when single-qubit Clifford gates are allowed, thus answering open questions by Aaronson, Gottesman, Gowers, and Wigderson. Concretely, we get $\Omega(n \sqrt{\log n})$ bounds for exact ancilla-free synthesis of subset-zeta and binary Fourier families.

Moreover, we show that the claim for element distinctness itself translates to quantum circuits by showing that for any fixed finite gate set, a quantum circuit solving the problem exactly will require a number of multi-qubit gates that is superlinear in $N = 2w 2^w$ for a list of $2^w$ words of length $2w$. An immediate consequence is that the same is true for sorting.

The folder `lean` holds Lean formalisations. As we build on top of the November 24 OpenAI results, the Lean code for those results are vendored and included here as a Git submodule. The folder `note` contains a mostly human-readable document; a clean write-up is underway.
