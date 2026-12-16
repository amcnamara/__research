# Choosing a cut by the number of changing diagonal positions

December 16, 2026. Family 947, BIAS, r1871. The [simultaneous section test](one-corrected-parity-after-shuffling-the-entire-address-circuit.md) can fail even on the first four labels. Here is a randomized answer on a larger promise. It works at **full address rank**, requires no successful dummy substitution and does not ask for the words.

## Promise and first conclusion

Use the [same public walk](getting-square-root-advantage-from-unsatisfied-dummy-prefixes.md#obtaining-the-list-from-the-formula-alone), with all gates counted. There are $`m=2^k`$ source bits, $`d=2^{\lceil \log_2 k^2\rceil}`$ diagonal cells and $`2k`$ enabled flips. We have only the signed proper ternary formula and the arity $n$ after arbitrary renaming and polarity changes. The actual two latent vectors $`v,w`$ are independent over the binary field. A fixed bound $t$ on half their distance is known. It may be prescribed as a function of $k$, which is recoverable from the arity in the fixed grammar. The actual distance is even and positive. All auxiliary positions are legal inputs of the cut.

For $`1\le t\le k`$, an ordinary parity on these positions can attain excess over one half of at least

```math
 \frac{d-2t}{2(d-t)\binom dt}-2^{-2(d-1)-1}. \qquad (1)
```

At every $`t=O(k/\log k)`$ this gives an inverse polynomial on **all** prints satisfying just the distance bound and grammar, including those for which the true displacement is almost never observed. Indeed $`\binom dt\le(ed/t)^t`$ and the input length lies between $m$ and a polynomial in $m$. For a fixed promised class one may use its maximum $t$ on every input. There is no need to know which positions changed or even the true distance. A second construction improves the constant at distance two using a genuine two-position correction.

The cost comparison with [the earlier half-diagonal threshold](how-much-of-the-public-diagonal-must-one-xor-read.md) is on a different parameter. That result charged an appended linear reading of many varying positions. This one bounds the weight of the **true change**. We use the unaugmented grammar and do not assume a bank of new positions.

## The zero mask to delete

Use [cell incidence](../experiments/reading_a_parity_without_an_anchored_public_word.py) to recover the $d$ loops. A signed polarity flip does not affect a parity difference. Omit any one loop. Write $`N=d-1`$. The change on those $N$ positions has weight between one and $`2t`$. Pick a distribution of unbiased $`2t`$-wise independent mask bits maximizing its mass $M$ at zero. By averaging permutations take it symmetric. Given a nonempty change of the promised size, its dot product with the mask is fair. Delete the zero mask and renormalize. Now the probability of success is $`1/(2(1-M))`$, an excess of $`M/(2(1-M))`$. No sign of the correct answer has been used.

The finite extremal problem is the maximum point mass under limited independence, also called the minimum min-entropy problem. I used [Peled, Yadin and Yehudayoff, version 3, equations (2.3) and (2.5) and Theorem 2.2](https://arxiv.org/pdf/0801.0059v3#page=9). In particular grant Prékopa's adjacent-root description of a dual optimum. Their [Theorem 1.1](https://arxiv.org/pdf/0801.0059v3#page=5) already controls the leading logarithmic cost. For exact bases and intervals of the marginal parameter compare [Berend, Ernst, Kontorovich and Kumar, 2026](https://doi.org/10.1007/s10959-026-01487-4), also [Sections 2 and 3 of the preprint](https://arxiv.org/pdf/2407.18688#page=4). I need the unbiased probability at a growing order, to relative error tending to zero. The adjacent roots suggested keeping the unit shift in the orthogonal expansion below. I make no priority claim for this estimate.

For $`2t\ge N`$ take the uniform law, so $`M=2^{-N}`$. Otherwise I obtain

```math
 \frac{N+1-2t}{(N+1)\binom Nt}\ \le\ M\ \le\ \frac{1}{\sum_{j=0}^t\binom Nj}. \qquad (2)
```

The upper estimate follows by squaring the sum of all parity signs of degree at most $t$. The expected square is the number of those signs and the square at zero is its square. For the lower estimate let $Z$ have the ordinary binomial law with $N$ trials and parameter one half. The distribution of the mask weight must agree with $Z$ on every moment through $`2t`$. Conversely those moments suffice, by treating the probability of specified ones as a falling factorial moment and using inclusion-exclusion. The finite dual minimizes $`\mathbb E P(Z)`$ over polynomials of degree at most $`2t`$ with $`P(0)=1`$ and nonnegative values at $`1,\ldots,N`$. It has an optimum of the form

```math
             P(x)=\frac{Q(x)Q(x-1)}{Q(0)Q(-1)}, \qquad Q(x)=\prod_{i=1}^t(x-r_i).
```

Here $`r_i,r_i+1`$ are disjoint pairs in $`1,\ldots,N`$. Equivalently, take a vertex optimum. A bounded objective sublevel bounds every evaluation since each point has positive probability. Vandermonde interpolation then bounds the coefficients. At a vertex there are $`2t`$ integer zeros. The sign between the first and second roots must be negative, hence the two roots are consecutive. The same holds for each successive pair.

## The shift in the binomial weight

Use the binary Krawtchouk polynomials $`K_j(x)`$ with generating function $`(1+z)^{N-x}(1-z)^x`$. Put $`C_j=\binom Nj`$ and $`C_{-1}=0`$. Orthogonality is immediate by averaging the product at two indeterminates $`z,u`$, which gives $`(1+zu)^N`$. Decrementing $x$ multiplies the series by $`(1+z)/(1-z)`$, so

```math
       K_j(x-1)=K_j(x)+2\sum_{i\lt j}K_i(x).
```

Expand $`Q=\sum_{i=0}^t b_i K_i`$. Write $`s_i=\sum_{j\ge i} b_j`$, $`w_i=C_i-C_{i-1}`$ and $`z_i=C_i+C_{i-1}`$. Then

```math
\begin{aligned}
 \mathbb E[Q(Z)Q(Z-1)]&=\sum_{i=0}^t C_i b_i\left(b_i+2\sum_{j\gt i} b_j\right) =\sum_{i=0}^t w_i s_i^2,\\[0pt]
 Q(0)&=\sum_{i=0}^t w_i s_i,\qquad Q(-1)=\sum_{i=0}^t z_i s_i .
\end{aligned}
```

In the first sum the inner product is $`s_i^2-s_{i+1}^2`$. The endpoint identities follow by the same summation by parts, using the shift at zero. Since $`0\le z_i\le (N+1)w_i/(N+1-2t)`$, Cauchy–Schwarz with weights $`w_i`$ gives

```math
 Q(0)Q(-1)\le\frac{N+1}{N+1-2t}\,C_t\sum_i w_i s_i^2.
```

This proves (2). In particular the leading constant holds throughout $`t=o(N)`$.

## Cost and rounding

[The sampler](../experiments/parities_for_a_short_change_of_the_public_diagonal.py) enumerates the $`\binom{N-t}{t}`$ placements of adjacent pairs and obtains a primal law on the optimum zeros and zero itself by Lagrange interpolation against the binomial law. Complementary slackness and the nonsingular interpolation matrix give the nonnegative law there, including possible zero weights. The code checks the moments. This direct version limits the work to $`\binom dt\le n^c`$ for a fixed $c$, returning a uniform parity on a decline. That includes the stated inverse-polynomial regime, taking $c$ large enough for its fixed constant. For the construction at every larger radius one may instead solve the explicit rational moment program on $`N+1`$ weights by the polynomial-time rational linear programming theorem, for example [Schrijver, Theory of Linear and Integer Programming, Theorem 13.4](https://promathmedia.wordpress.com/wp-content/uploads/2013/10/alexander_schrijver_theory_of_linear_and_integerbookfi-org.pdf#page=183). All coefficients have polynomial bit length, by the binomial sum for each moment. The enumerator is the implementation tested here.

For each nonzero mask, round its renormalized mass down to a multiple of $`2^{-3N}`$. On the residual mass use a fresh fair parity on those $N$ positions. The lost excess is below $`2^{-2N-1}`$. Equal-weight masks have equal rounded counts. Use $`3N`$ fair bits to locate an interval, divide by its per-mask count and unrank the subset by binomial coefficients. This uses at most $`4N`$ bits on every tape. Equation (2) gives (1).

As a check on the scale, consider a **fixed** rule for cutting array values when no other positions supply extra information and all latent pairs at the promised distances must be covered. Take vectors of length $N$ and weight at most $t$ and append their parity so that their full distances are positive even integers at most $`2t`$. Translate to avoid zero, possible for instance by a vector of odd parity. All pairs are valid. There are $`S=\sum_{i=0}^t\binom Ni`$ vertices. Each bit separates at most $`\lfloor S^2/4\rfloor`$ edges. Thus even a randomized coloring has some pair with excess at most $`1/(2(S-1))`$. A circuit-aware reader can exploit other positions and choose a different rule on every print. This clique alone cannot upper-bound it.

## An actual correction at distance two

For each recovered loop $i$ the common change indication $`D_i=v_i+w_i`$ is available as a single signed position. Inspect the original rows containing that loop. Its base occurs twice with opposite signs. Every other cell occurs four times. The third names of the two-cell clauses occur either once or twice with the same sign. Thus the base is unique by these tests. In its two rows the sole shared literal gives $`D_i`$ with its correct sign. This uses exactly the alias and pair conventions of the unaugmented print.

Partition the loops uniformly into sets $`A,U,J`$ of sizes $`d/2,q,b`$ and a remainder, with $`q+b\le d/2`$. For a public assignment $X$ use its raw loop bits $`X_i`$ without reorientation. Take

```math
 C(X)=\sum_{i\in A} X_i+
       \left(\sum_{i\in U}D_i\right)\left(\sum_{i\in J}X_i\right).
```

The second term is a table on $`q+b`$ individual positions, using the signed literals for the first factor. At distance two, the change of this term is one exactly when one flip lies in $U$ and one in $J$. Both then lie outside $A$, so a formerly missed pair is helped, and no correct pair is lost. On **each** legal pair the success probability is

```math
            \frac{d}{2(d-1)}+\frac{2qb}{d(d-1)}.
            \qquad (3)
```

Even $`q=b=1`$ strictly improves the balanced parity. This disproves a possible extension of the array-only upper bound to arbitrary public corrections without any lower-order loss. With two independent uniform flips before excluding equal indices, the mean of the product of cut signs is $`-4qb/d^2`$. In particular it need not be nonnegative. This is an obstacle to using just the square of an ordinary walk eigenvalue in the converse.

A fixed clock can approximate (3) to within $`d^{-4}`$ by numbering the partitions, using a power-of-two range at least $`d^4`$ times their count and reducing modulo the count. At $`d=4`$, $`q=b=1`$, choose $A$ directly among the six possible pairs. The uniquely missed edge is $A$. The other two indices can be taken in either order. Twelve fair bits reduced modulo six give worst success $`3413/4096`$. This is sharp **on the six simultaneous unit-vector edges with this tape size and two correction positions**. Each fixed tape misses at least one edge by the [triangle argument](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#the-first-obstruction), so one edge must lose at least $`\lceil4096/6\rceil=683`$ tapes. For this bound fix one formal pair per edge even if its common wires differ from those on the other edges. On actual inputs with only two satisfying words we have proved an achieved rate, with no such six-edge upper bound.

## Reproduction

All checks below passed in the extracted archive of `0a14541d8`.

* [The rational sampler](../experiments/parities_for_a_short_change_of_the_public_diagonal.py), `ceb007552`, checked 3,568 shifted basis products, 90 finite parameter choices and 12,834 interval endpoints. At $`d=64,t=3`$ the zero mass is $`193/8220160`$. The least rounded excess is more than 97 percent of the array-only upper estimate.
* [The full walk test](../experiments/short_changes_on_all_signed_rows_of_the_public_walk.py), `91b307f3e`, uses the first growing size $`k=2`$. Starting from [the four-index obstruction](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#the-first-obstruction), extend the coefficients to all 64 positions per polynomial. Add two full steps both flipping index zero. All four steps are enabled. The compact clause list agrees row for row with the previous printer on the reduced case. The full print had **1,909,322 positions and 8,038,625 clauses**. With names shuffled, signs flipped and rows reversed, the reader recovered the loop positions 336610, 921044, 1343045 and 1524889. Both true words passed every original row. The bounded laws at radii one and two gave $`341/512`$ and $`585/1024`$ success on this pair.
* [The correction](../experiments/using_one_visible_change_to_correct_the_diagonal.py), `b3feaac96`, counted every partition in five controls up to ten loops. It tested three signed layouts on the reduced print and a new signed full print. On the latter the change readings were literals $`-758631,1428216,666719,-1015436`$, in recovered loop order. Both true words satisfied all clauses. The twelve-bit rule succeeded on 3,413 tapes. There was no transfer of gate labels or assignments to the reader.
* [ShiftedDiagonalMoments.shifted_bound](../lean/ShiftedDiagonalMoments.lean) at `0a14541d8` checks the two finite triangular sums and product estimate for arbitrary ordered coefficients and admissible head masses. The [captured lookup](../metrics/lean-search-benchmark/captures/adjacent-zero-pairs-in-a-diagonal-parity-law.json) turned up other double sums without this shift. Lean 4.19.0 at trust zero reports `propext`, `Classical.choice` and `Quot.sound`. The binomial orthogonality, duality, mask law and layout arguments are mathematical proofs here.

```sh
python3 -B experiments/parities_for_a_short_change_of_the_public_diagonal.py
python3 -B experiments/short_changes_on_all_signed_rows_of_the_public_walk.py
python3 -B experiments/using_one_visible_change_to_correct_the_diagonal.py
R=$(pwd)
cd ../math
lake env lean --trust=0 -DwarningAsError=true "$R/lean/ShiftedDiagonalMoments.lean"
```

At the unrestricted radius $`t=k`$, (1) is superpolynomially small. This does not supply the missing BIAS operation there.
