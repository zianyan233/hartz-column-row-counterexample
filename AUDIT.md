# Proof and verification interface

## Source

Michael Hartz, [Every complete Pick space satisfies the column-row property](https://doi.org/10.4310/ACTA.2023.v231.n2.a2), *Acta Math.* **231** (2023), 345–386. [Definition 1.1, p. 346](https://intlpress.com/site/pub/files/_fulltext/journals/acta/2023/0231/0002/ACTA-2023-0231-0002-a002.pdf#page=2) requires column norm at most one to imply row norm at most the stated constant. A finite tuple suffices, by adding zero entries. [Question 5.3, p. 384](https://intlpress.com/site/pub/files/_fulltext/journals/acta/2023/0231/0002/ACTA-2023-0231-0002-a002.pdf#page=40) concerns constant **one** on the intermediate ball spaces. The broader classifications in Questions 5.2 and 5.4 are separate. The published PDF consulted has SHA-256 `8a7185de4387b8c2b2e711ddb34558cd1c060e9e8f5982f30601c7dc8ba741e8`.

## Analytic bridge, written in the paper

The Taylor expansion of the kernel contributes $(a)_n/n!$ in degree $n$, and expanding the inner product power contributes $n!/\alpha!$. Consequently the squared monomial norm is $b_\alpha=\alpha!/(a)_{|\alpha|}$. Evaluation is continuous by Cauchy–Schwarz and the finite diagonal kernel. Local uniform convergence and Taylor uniqueness identify the weighted sequence space isometrically with the analytic kernel space. No transfer between different kernel parameters is assumed.

For a sequence $f$, its squared norm is the supremum of $\sum_{\alpha\in S} b_\alpha|f_\alpha|^2$ over **all** finite sets $S$. For two outputs the sets may be chosen independently. Finiteness of these suprema and the operator inequalities are thus equivalent to the energy-bound tests in the code. Every output coefficient of multiplication by $p$ is a sum over at most four predecessors, so passage to arbitrary sequences requires no interchange of infinite convolution sums. A bounded column gives bounded individual multipliers and hence a bounded row; the row need not be contractive.

These standard analytic identifications and completeness are not Lean theorems in this package. The paper proves the open interval and both exact norms over it. Only the rational witness needed for the universal question is formalized.

## Lean theorem map

- [HartzCore.lean](lean/HartzCore.lean#L85-L104): `Index` is the set of all four-tuples of nonnegative integers, `wt` the factorial weight above with $a=231/100$. [Lines 28–82](lean/HartzCore.lean#L28-L82) bound the tail and all parity cases, not just the first few levels. [Lines 129–183](lean/HartzCore.lean#L129-L183) transport the weight exactly along $x\mapsto x+2e_i$ and bound the total outgoing cost.
- [HartzColumn.lean](lean/HartzColumn.lean#L13-L70): `T` computes the actual coefficient convolution by $p$, omitting illegal predecessors. The zero-weight terms in Cauchy–Schwarz have zero coefficients. [Lines 71–135](lean/HartzColumn.lean#L71-L135) sum by injective reindexing for each coordinate. The auxiliary set `parents` may contain unused points when subtraction truncates to zero; these only add nonnegative terms. The common ancestor set for the two outputs prevents double-charging the input norm. `complex_column` proves an inequality for every real and imaginary component and independent output sets.
- [HartzWitness.lean](lean/HartzWitness.lean#L41-L142) expands the second convolution on the unit monomial. The output set contains the diagonal indices $4e_i$ and the mixed indices $2e_i+2e_j$. The proof uses at least one ordered contribution on a diagonal and at least two on a mixed index. Multiplicities are counted before merging equal output indices; no orthogonality is assumed between contributions to the same index.
- [Final interface](lean/HartzWitness.lean#L166-L215): `ComplexSeq` represents the real and imaginary parts, `first` and `second` apply the common scalar $28/41$ to $T$ and $T^2$, respectively. The input $(p,u_0\cdot1)$ has squared energy at most $B=u_0+u_0^2$ in every pair of finite tests, but the row output has energy strictly greater than $B$ on the explicit set `out`. The theorem `Hartz.counterexample : column_contracts ∧ ¬row_contracts` has no hypotheses about the validity of a numerical search, spectral estimate or multiplier inequality.

## Cross-checks

The first proof uses coefficient Cauchy–Schwarz. The second, in Section 4, uses the Fischer adjoint only before converting weights. Extra coordinates shift the two denominator factors by their total degree; no estimate discards this shift in the wrong direction. Independently, [gram.py](verification/gram.py) computes direct coefficient Grams by parity and level and applies rational Schur elimination, including checks of the remaining entries in each zero-pivot row. Its two singular cases occur at the predicted even levels.

The audit checks the mathematical and computational scope. It is not a priority guarantee, and it is not journal peer review.
