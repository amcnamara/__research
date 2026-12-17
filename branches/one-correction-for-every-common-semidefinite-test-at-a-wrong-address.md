# One correction for every common semidefinite test at a wrong address

December 17, 2026. BIAS, family 947, r1876. Working proof.

An address score might discard the usual low-degree variables and instead optimize clause error using an arbitrary common semidefinite representation of the word set. **Even exact positivity on arbitrary common features admits exponentially small errors on all the actual old clauses at once**, simultaneously at every proposal on some genuine inputs. In this assertion positivity and affine identities of the representation are exact. The errors on the old clauses can be positive.

Use the [genuine signed pair](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $`c=1`$, with $`m=2^k`$ and $`n=\lfloor m/k^3\rfloor`$ old names. Fix $`0\lt\eta\le1`$. We use
```math
                  H=\Theta\left(\frac{n\log\log n}{(\log n)^{2+2\eta}}\right).
```
All implied constants below can depend on $`\eta`$. The argument grants the [whole-table comparison at `c9f153009`](a-semidefinite-test-of-the-genuine-gap-without-any-selected-noise.md#removing-the-noise-from-the-chosen-positions). That comparison concerns a nonnegative matrix. The step here is to pass to a **primal probability correction**, then use a family indexed by different old *clause lists*, with a column assignment to every signed wire independent of that index.

## A correction lemma

Take $N$ groups, each with $B$ slots of one bit, where $B$ is a power of two of order $`(\log N)^{2+2\eta}`$. Let $`\sigma`$ independently select one slot per group, and $Y$ be the full array, both uniform. Write $`H=N\log\log N`$. Let $D$ be a density on the $N$ selected bits relative to the uniform measure. It may have either sign, has mean one and sup norm at most $`2^N`$, and is positive on squares through order $`d=\Theta(N)`$. For fixed $`\sigma`$ put
```math
              L_\sigma(f)=\mathbb E_Y D(Y_\sigma) f(Y).
```

The [comparison (2)](a-semidefinite-test-of-the-genuine-gap-without-any-selected-noise.md#removing-the-noise-from-the-chosen-positions) gives constants $`c_0,c_1\gt0`$ such that for every nonnegative matrix $U$ of real positive semidefinite rank at most $`2^{c_0 H}`$,
```math
              \mathbb E_\sigma L_\sigma(U(\sigma,\cdot))
                       \ge -2^{-c_1H}\|U\|_\infty .                \qquad (1)
```
The norm covers **all** rows and columns. For the prior input see [Kothari and Lin, version 2, Fact 3.1 and Lemma 3.3](https://arxiv.org/pdf/2612.02300v2#page=8). Their factorization smooths the column factor. The cited comparison squares a detector for the absence of selected noise before taking its conditional expectation. Thus (1) uses the original columns, including the original density, without a smoothing loss.

For comparison I also considered repeating each selected bit on $`\lceil\sqrt{k}\rceil`$ copies and reading the majority. The probability of a wrong majority is at least the probability that all copies flip. To reach $`2^{-\Omega(k^{3/2})}`$ in this way would require a flip probability at most $`2^{-\Omega(k)}`$. This is a much more expensive regime in the moment estimate of Lemma 3.3 than the inverse power of $`\log N`$ used in (1). I use the detector with **one** bit per slot, without any claim that repetition at the detector's noise rate suffices.

Let $`Q(Y)`$ be any positive semidefinite matrix on the full column set, of size at most $`2^{c_0 H}`$. It can be a direct sum, need not encode polynomials of bounded degree, and can have arbitrary precision or norm. For any $`\lambda\gt0`$, except for a fraction at most $`2^{-c_1 H}/\lambda`$ of selectors, there is one ordinary probability measure $`\nu`$ on columns such that
```math
                  L_\sigma(Q)+\lambda\mathbb E_\nu Q\succeq0.        \qquad (2)
```

Indeed on a bad row the compact convex set
```math
                   L_\sigma(Q)+\lambda\,\mathrm{conv}\{Q(Y)\}
```
is disjoint from the closed positive semidefinite cone. Strict separation gives a linear functional nonnegative on the cone by scaling, negative everywhere on that compact set. Write the functional as trace pairing with $`P_\sigma\succeq0`$ by self-duality. Its maximum on the $`Q(Y)`$ is positive, since a functional zero on every column is zero on $`L_\sigma(Q)`$. Divide by this maximum. Put $`P_\sigma=0`$ on the other rows. Then
```math
                   U(\sigma,Y)=\mathrm{tr}(P_\sigma Q(Y))
```
is between zero and one throughout, is zero on good rows and has signed average below $`-\lambda`$ on every bad row. Apply (1). We never need to bound the norms of the unnormalized separating matrices.

[RepairingAllTheAddressTestsInOneTable.lean](../lean/RepairingAllTheAddressTestsInOneTable.lean) at `ecc96d235` checks strict separation, normalization and the exceptional fraction in the form of an unnormalized finite sum, for a closed convex cone given the signed matrix estimate. It passed Lean 4.19 with trust zero and standard axioms. The use of (1) for the cone of symmetric matrices and the construction below are mathematical arguments.

For a good selector set
```math
                    P=\frac{L_\sigma+\lambda\mathbb E_\nu}{1+\lambda}.
                                                                    \qquad (3)
```
This is a mass-one linear functional on **all** functions of the columns. It can have signed point weights. It respects all linear identities, including affine ones, and takes $Q$ to a positive semidefinite matrix. In particular a common spectrahedron containing lifts of the columns still contains the matrix and coordinate vector obtained by (3), by lifting each column once and including its positive matrix in $Q$. This holds without a dual attainment assumption. All tested positive matrices can use the **same** correction. Nonnegative slacks for individual inequalities can be included as scalar diagonal entries.

## Old clauses varying with the row

Use the [cubic bipartite graph and odd charge of the control](a-semidefinite-test-of-the-genuine-gap-without-any-selected-noise.md#the-old-formula-and-its-two-kinds-of-inputs), with one odd vertex, the other vertices even, and edge expansion at least $`1/16`$. Here $N$ is the number of **edges**, and a group is an edge. Use the sizes doubling from the complete bipartite graph with three vertices in each part. Choose the largest such size with $`NB\le n/4`$, rounding $`(\log N)^{2+2\eta}`$ up to the next power of two for $B$. This gives the indicated order of $H$.

For clarity the required $D$ is the cut functional before decoding any additional slots. Let $`d=\lfloor N/256\rfloor`$. Give a character on at most $`2d`$ edges mean zero for a noncut and otherwise the sign given by the total charge of the smaller shore. Give heavier characters mean zero. Each used shore has size at most $`32d\le N/8`$ by expansion. Two shores of the same cut differ by the empty or the whole vertex set by connectivity, so the choice is unambiguous. Gram entries split by classes modulo cuts. Inside one class the three smaller shores for a triangle have symmetric difference with empty cut and size less than the vertex count. Their difference is therefore empty. The three signs multiply to one, giving a positive rank-one block. The constant moment is one and Fourier inversion gives the $`2^N`$ sup bound. At each vertex the parity violation has expectation zero, since the incident edges form its cut. Each of the four forbidden local patterns has nonnegative mass by the square test and their sum is zero, hence each has zero mass.

Use the $`NB`$ old bits $Y$ and one activation $a$. Fix an edge $`e_*`$ incident with the odd vertex. For **each** of its $B$ slots include a bit equal to $a$ XOR the bit in that slot, by complete gates. A row $`\sigma`$ checks even parity at each even vertex and odd parity at the odd vertex on the indicated three selected slots, using the changed bit of $`e_*`$ at the odd vertex only. Each parity check uses its four proper ternaries. In addition require the following.

* If $`a=1`$, fix all $Y$ and a separate set of at least $`n/4`$ free positions to zero. Leave those positions unrestricted at $`a=0`$.
* One can take any disjoint proper unique old payload of up to $`n/4`$ bits. Fill unused positions by zero pads. Use full sign padding for short clauses and ordinary pins. Three reserved pads can be fixed by their seven forbidden records.

At $`a=0`$ the selected edge bits would have to satisfy the odd charge system, which is impossible by summing. At $`a=1`$ all raw data vanish and the one changed occurrence supplies exactly the required odd parity. The auxiliary bits are determined. **Every row gives a unique old word, the same word for all rows.** No part of the definition of the payload depends on the slot choices.

## The actual column assignments

Use a fixed signed layout, including a common list of slots for the ordered clauses, across $`\sigma`$. Thus the clauses at the selected positions change but the number and order of all positions can be fixed. The final polarities and permutations are arbitrary. Use the first $`R=26k(s+2)`$ random raw measurements. The probability that their restrictions to the free positions fail full row rank is at most
```math
                            2^{R-n/4}.
```
For each aggregate proposal $z$ pick any raw answer vector with this total. At $`a=0`$, take the payload's unique word, the given column $Y$ and the complete XOR copies. Solve for the free bits giving the raw answers by one right inverse. Compute every other gate including every intermediate prefix, with the outer guard zero and both later endpoint settings for $z$. The construction is independent of $`\sigma`$. The use of the payload's word is in the existence proof and gives no data to the score.

The only possible false clauses are among the parity checks. Each one on either display has an indicator $`V_j`$ with
```math
                           L_\sigma(V_j)=0 .                          \qquad (4)
```
It is a forbidden local assignment on the selected edge bits because the extra XOR copies at $`a=0`$ agree with their inputs. In particular the entire entropy of the **unselected** slots remains available in (1). This is why we put the selection in the clause list. There are no internal selection gates in this argument. If the private contradiction is removed with markers zero the same verification applies.

This assigns columns even for a formal address with a bad later hit or coinciding late endpoints. The imposed test is old and gate consistency at a proposed address. It does not additionally require distinct endpoints on a proposal that fails that check. At the **true** proposal use the genuine pair with $`a=1`$ for actual feasibility. Its two verified words are distinct under the promise, and this promise and the public checks do not depend on $`\sigma`$. The columns with $`a=0`$ are used only to construct a functional.

## What can be tested together?

The following quantifiers distinguish a common lift from arbitrary processing. Fix all generating data other than $`\sigma`$, including the layout. For each proposal use any common list of positive semidefinite matrix functions on candidate signed words or pairs. Allow a total size $`2^{cH}`$ for a sufficiently small positive constant $c$, counting a list by direct sum. The measured rows, late coefficients, payload, graph, all selectable positions and the proposal can enter the choice. The **column evaluations** of the list must be common across $`\sigma`$. Even this restriction allows selecting among the list after reading the entire signed input. Positive congruences with arbitrary row-dependent coefficients are also permitted.

For example, on the full candidate word table consider a collection of real features whose joint linear span in the columns, across the rows, has dimension at most $`2^{cH}`$. Take the column vector of a common basis and its outer product. Positivity on this one matrix allows squares of **all** those features and their linear combinations, including combinations chosen freely after reading the old clauses. This need not be a Fourier-sparse basis. A procedure with at most $q$ binary observations identifying its chosen feature list among alternatives can simply pay a factor $`2^q`$ in the size. There is no restriction on its operations selecting the observations.

Take $`\lambda=2^{-\gamma H}`$ for sufficiently small $`\gamma\gt0`$. By (2), except on a $`2^{-\Omega(H)}`$ fraction of selectors, the following all hold simultaneously at every one of the $`2^{26k}`$ addresses.

* There is one functional (3) at that proposal meeting all the positive tests. It respects every pointwise affine identity on the candidate columns. This includes all equations identically satisfied there even with arbitrary multipliers.
* Every printed forbidden event has mass in $`[0,\lambda]`$ by (4). The sum of these errors over all the actual clauses of both displays is at most $`2^{-\Omega(H)}`$. Only $`O(N)`$ clauses can contribute.
* These assertions apply to exact lift variables for any common spectrahedral relaxation containing lifts of **all** column assignments, including inconsistent ones. For example it may contain lifts of all words and project affinely to clause indicators on each triple of positions. The optimum minimum error on the selected list is therefore at most the indicated bound. Requiring a margin to certify error larger than any fixed inverse polynomial fails here.

The first item is a statement about applying (3) to functions of the words, or using the resulting moments as coordinates of a relaxation. Pointwise Boolean identities hold under the functional. Requiring every moment to factor into first moments would instead ask for a word.

## Signed tests of the errors

Allow the error on each row $j$ to be multiplied by any bounded signed function $g$ in a common real column space of dimension at most $`2^{cH}`$, again with a row-dependent choice after inspection. Normalize by $`\max_Y |g(Y)|\le1`$. The simultaneous guarantee is
```math
                    |P(V_j g)|\le 2^{-\Omega(H)} .
```
Indeed choose the worst $g$ separately on each $`\sigma`$, with sign making the original $`L_\sigma`$ evaluation nonnegative. The maximum exists by compactness in the finite-dimensional column space. The matrix of these choices has ordinary rank at most the dimension bound. For a fixed vertex and forbidden pattern split the event into the $`B^3`$ rectangles specifying the three chosen slot indices on the selector side and the forbidden three bits on the column side. Each rectangle has signed mean zero by (4). Apply [the signed multiplier estimate (6)](a-semidefinite-test-of-the-genuine-gap-without-any-selected-noise.md#signed-multipliers) on each rectangle. This estimates the **average of the worst absolute values**, with an exponentially small bound even after summing the rectangles. Markov and a union bound over clauses and proposals give the assertion for $`L_\sigma`$ with a possibly smaller exponent. The change to (3) adds at most $`\lambda`$ to the bound.

One can thus include dense linear combinations of bounded-degree tests, and arbitrary unrelated column functions too, subject to the dimension and normalization conditions. A multiplier having a large norm off the true word is charged at that norm. For arbitrary tilted functions never evaluated on the comparison columns, the argument says nothing about their apparent values on the true assignment alone.

## Signed difference and limits of the test

Average also over the random generating data and common coins for any specified procedure, independent of the placement except through the allowed selections. There is one fixed $`\sigma`$ defining the old input **before** the measurements for which the probability of any failure is $`2^{-\Omega(H)}`$. This follows by averaging over $`\sigma`$, paying the rank failure on the free positions once. It also holds conditional on the genuine promise of probability bounded below. Size and margin budgets can absorb polynomially many calls if their total common feature lists and multiplier spaces are included. They can depend on the random tape.

For a score in $`[-1,1]`$ using the proposal only through the answers of these consistency tests with at least inverse-polynomial error tolerance, couple the two runs on the same print and coins. On the good event all the proposals pass. This applies to returning threshold decisions on individual or total errors with the allowed signed tests. It also applies to the optimal nonnegative errors themselves followed by any polynomially Lipschitz comparison. Thus the [signed difference](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress) is at most $`2^{-\Omega(H)}`$ in absolute value for this old input. A zero-tolerance comparison, a discontinuity at a smaller positive error, or reading arbitrary other values at an optimal lift is outside this conclusion.

Unlike testing a single matrix of success probabilities, this bounds the response of **feasibility at the wrong proposal**, with the same primal correction serving all allowed tests. It requires a common lift over the placements. An unrestricted reader can inspect every selected position, change its whole lift in response, or search for the actual word. With an empty payload and the layout, the present example even gives that word by clamping the activation and evaluating. The conclusion is about consistency scores and does not settle the class question.
