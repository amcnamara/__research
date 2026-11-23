# Reading witness-count bits after removing the multiplier factor

The cubic verifier phase has one data bit for each original input variable and each gate output, and one multiplier bit for each gate and the output pin. Summing over all assignments gives $2^m$ times the witness count, where $m$ is the number of multipliers. The lowest $m$ bits of the signed sum are therefore already known. A sum indexed by monomial selections gives direct access to the bits above them. [Cubic compiler](../PhysicalPnp/CubicEncoding.lean) · [Scaled expansion](../PhysicalPnp/PhaseResidue.lean)

## Which terms survive?

A true monomial changes the sign from $+1$ to $-1$. Write its sign as one minus twice its truth indicator. Expanding the product of these factors selects a subset $S$ of monomial occurrences. If their combined variable support is $U$, all variables in $U$ must be one. Summing over the remaining free variables contributes $2^{N-|U|}$ when the phase has $N$ variables. The unscaled contribution is therefore $(-2)^{|S|}2^{N-|U|}$. Two equal listed monomials have separate indices in this expansion. Monomial criteria for powers of two in Boolean function weights have also been studied in coding theory. [Expansion proof](../PhysicalPnp/PhaseResidue.lean) · [Khovratovich on Boolean weight divisibility](https://mk.cs.msu.ru/images/8/82/Khovratovich.pdf)

The compiler records put exactly one multiplier at the head of each monomial, followed by data bits. Write $h(S)$ for the number of distinct multipliers touched and $u(S)$ for the number of data bits left untouched. After dividing by $2^m$ the contribution is exactly

$$
(-1)^{|S|}2^{e(S)},\qquad e(S)=|S|-h(S)+u(S).
$$

Both summands in the exponent are nonnegative. To compute the low $k$ bits, retain only selections with $e(S)<k$. The Lean implementation `residueWord` uses arithmetic modulo $2^k$ for the sum. The proof `verifier_low_bits` identifies its integer counterpart with the requested residue for every bounded total verifier. At $k=w+1$ this recovers the full accepting-witness count because there are only $2^{w+1}-1$ binary words of length at most $w$. The reference implementation tests subsets of the published monomial list, so the bit saving alone gives no polynomial bound on its search. [Precision and verifier theorems](../PhysicalPnp/PhaseResidue.lean)

## Why parity can still have many contributions

For the first bit, a selection must cover every data variable and use at most one occurrence per multiplier. Each such selection contributes one modulo two. As a small experiment, compile repeated copies of the same positive unit clause on one variable and enumerate the retained subsets.

| Copies of the clause | Monomial records | Selections for 1 bit | Selections for 2 bits | Selections for 3 bits |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 6 | 1 | 22 | 57 |
| 2 | 10 | 7 | 112 | 518 |
| 3 | 14 | 31 | 514 | 3,197 |

All three formulas have one model. The table reports evaluations of `candidates` for the ordinary compiler. For the contradictory pair $[x]\land[\neg x]$, Lean also checks by finite enumeration that there are eight first-bit candidates. Their parity gives the correct count modulo two. [Parity characterization and finite example](../PhysicalPnp/PhaseResidue.lean)

There is a way to certify large cancellations without enumerating the interval where they occur. Choose occurrence sets $A\subseteq B$ such that $A$ already covers every data bit and every occurrence in $B$ has a different multiplier. Every intermediate selection is then a first-bit candidate. There are $2^{|B|-|A|}$ of them. If $B$ strictly contains $A$, toggling any one optional occurrence pairs opposite integer signs. The entire interval contributes exactly zero, so it can be omitted at every precision. [Interval count and cancellation proofs](../PhysicalPnp/PhaseResidue.lean)

For twelve copies of the positive unit clause, the compiler emits fifty monomials. One pair of locally checkable endpoint selections has eleven optional occurrences. Lean certifies at least 2,048 first-bit candidates this way, and the interval cancellation theorem applies to all of them at once. The source formula has just one input bit. The open algorithmic question is whether the retained selections of every compiled verifier admit a polynomially describable disjoint family of cancelling intervals together with a polynomially computable remainder. Overlapping intervals can double-count a cancellation, so the current certificate proves the value of one interval at a time. [Checked twelve-clause instance](../PhysicalPnp/PhaseResidue.lean)
