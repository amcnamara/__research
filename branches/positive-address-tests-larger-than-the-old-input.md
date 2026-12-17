# Positive address tests larger than the old input

December 17, 2026. BIAS, family 947, r1876. Working proof.

**We can allow a common positive matrix of size $`\lfloor n^{3/2}/k^{14}\rfloor`$ with exact clause constraints on a genuine address trial.** Here $`n=\lfloor 2^k/k^3\rfloor`$ counts old bits. All proposed addresses still pass with overwhelming probability on a fixed uniquely satisfiable old input. This crosses the [earlier limit on individual matrix size](exact-positivity-on-common-matrix-tests-of-the-address.md#adaptive-restrictions-on-the-selected-slots). The crucial change is that the selected moments of orders one and two vanish. We bound the whole matrix directly. We do not branch on those first two orders.

## The guarantee and costs

Use the same [scope on the signed pair](exact-positivity-on-common-matrix-tests-of-the-address.md#scope-on-the-genuine-pair) at $`c=1`$ with the following budgets and the family of old lists below. Allow two collections of common positive semidefinite matrix functions $Q$ on the candidate assignments, including the scalar one.

* For the first collection require $`\sum_Q D_Q^2\le n^3/k^{28}`$, where $`D_Q`$ is the size of the matrix. This is the new allowance.
* In addition one may use $`2^{k^2}`$ more blocks of sizes at most $`n^{1-\epsilon}`$, for fixed $`0\lt\epsilon\lt 1`$. This includes common linear programming lifts as in the earlier comparison.

Require rational matrix entries with numerator and denominator bit lengths at most $`2^{k^2}`$ on the constructed columns. As before it is enough to have common column evaluations over the old lists with the remaining data and coins fixed. Pay for the union of all blocks that may be chosen after inspecting the old clauses. Allow $`2^{k^2}`$ further common **arbitrary real** functions $g$, including one. Use separate collections if desired at each address.

Put
```math
                  q=k^2,\quad N=3q^2,\quad d=\lfloor q/128\rfloor,
               \quad t=\lfloor d/100\rfloor,\quad
                  B=\lfloor n/(16Nq)\rfloor .
```
We give $q$ old components with visible switches. For some old list fixed before measurements, with failure probability $`2^{-\Omega(k^2)}`$, at each address there is a real signed law $P$ of mass one satisfying
```math
             P(V_j g f(X))=0,\qquad P(Q)\succeq0                      \qquad (1)
```
for every violation $`V_j`$ of the signed clauses and prescribed address, every polynomial $f$ of degree at most $d$ on the selected bits of the active component, and all the stated functions. The law can keep all but one component at their actual setting. Even if up to $`\lfloor q/2\rfloor`$ components are specified arbitrarily after reading the clauses, it can leave those components at their actual settings, choosing its active component among the others. Only old positions in those components are being kept fixed. The measurement prefixes through them may change. No word or identification of an active component is supplied to the test.

Joint positivity is imposed on the stated blocks themselves. For example one may use an outer product of a large list of Boolean functions and test its entire positive matrix with arbitrary coefficients. If products with selected polynomials are needed in those squares, their joint matrix must also be covered by the common budgets. The [previous bound](exact-positivity-on-common-matrix-tests-of-the-address.md) gives more freedom on those factors for smaller blocks.

## No cuts of size one or two

Take two vertices $`L_{ij},R_{ij}`$ for each pair of indices modulo $q$. Join $`L_{ij}`$ to $`R_{ij},R_{i+1,j},R_{i,j+1}`$. Use one edge per logical bit. Horizontal cycles, one for each $j$, use the first and second edges. Vertical cycles, one for each $i$, use the first and third. The graph is connected.

A cycle crossing a cut uses at least two cut edges. If a nonempty cut of size at most two meets a first edge, its two edges must lie both on one horizontal and on one vertical cycle. Those cycles share only one edge. Without a first edge one family of cycles would be entirely uncut. Then both colors on those cycles would force all the other cycles to cross, again impossible.

For a cut of size $`s\le8d`$, at most $`s/2`$ cycles in each family cross. All uncut cycles have one common color by their intersections. The other shore has at most $`2(s/2)^2`$ vertices, less than one third of the total. Call it the small shore, taking the empty shore for the empty cut.

## A signed law on the edge bits

Use one odd vertex. Define a mass $`\mu`$ on the $N$ bits by its character expectations. On a cut of size at most $`8d`$ take the sign of the charge of its small shore. Else take zero. The small shores of three such cuts whose symmetric difference is empty have empty symmetric difference by connectivity and the size bound. Thus the moments are nonnegative on squares through degree $`4d`$ by the [signed cut Gram argument](../lean/PlantingSignedClauseMoments.lean), `SignedClauseMoments.three` and `positive` at `9eb2d1a77`. In detail, in a character basis of degree at most $`4d`$ the matrix splits by cosets modulo cuts. Inside a coset the sign rule for triangles gives a positive rank-one matrix with diagonal one.

The mean of one is one. Each vertex parity has its required sign as its expectation. Each of the four forbidden triples at that vertex has zero mass. Indeed their sum is the wrong-parity indicator and their individual masses are nonnegative by the square test. By Cauchy–Schwarz they also vanish after multiplication by any polynomial through degree $`4d`$. Finally
```math
                \max_x 2^N|\mu(x)|
                 \le\sum_{j\le8d}\binom Nj\le 2^{O(k^2\log k)}.      \qquad (2)
```
This uses Fourier inversion. A crude exponential in $N$ in this estimate would be too expensive.

## Putting the random signs in the clauses

In each component use a switch $a$, $B$ slots $`Y_{ei}`$ for every edge $e$, a companion $`a\oplus Y_{ei}`$ for **every** slot and $`\lfloor n/(4q)\rfloor`$ free bits. Use complete XOR gates. Impose that $`a=1`$ fixes all slots and free bits to zero. Give each edge one selected slot $`\sigma_e`$ and an independent sign bit $`b_e`$. These choices enter only through literals in the parity clauses.

Designate one occurrence at the odd vertex. For the selected slot value $y$, use the following literal truth value at an occurrence.

| Occurrence | $`b_e=0`$ | $`b_e=1`$ |
| --- | --- | --- |
| Ordinary | $y$ | $`1-(a\oplus y)`$ |
| Designated | $`a\oplus y`$ | $`1-y`$ |

Print the four proper clauses per vertex for its specified parity. At $`a=0`$ the supplied bits on both occurrences of each edge are $`X_e=Y_{e,\sigma_e}\oplus b_e`$. Summing the parity equations gives an impossibility. At $`a=1`$ the unique settings give all ordinary bits zero and the designated one one. This extends the [one special occurrence](one-correction-for-every-common-semidefinite-test-at-a-wrong-address.md#old-clauses-varying-with-the-row) to put a random sign on every **active** edge while leaving all inactive positions unchanged.

The $q$ components fit with room for any fixed proper unique payload on at most $`n/4`$ separate positions and the remaining zero pads. Use all sign paddings with distinct fixed pads for short implications and seven exclusions to initialize three pads. Give the full input arbitrary common literal signs and shuffles across the different lists. Every choice of $`(\sigma,b)`$ in all the components gives the same unique old word.

Fix the remaining generator coins. The first $`R=26k(s+2)`$ old raw measurements have full row rank on each set of free bits except with probability at most $`q2^{R-\lfloor n/(4q)\rfloor}`$, where $s$ is the printer's sharing parameter. For one proposed address and one choice of active component, set just its $`a=0`$, let its array $Y$ vary freely, and take true values in the rest of the old input. Solve for the active free bits by a fixed section giving prescribed raw totals for the proposal. As in the [signed columns](one-correction-for-every-common-semidefinite-test-at-a-wrong-address.md#the-actual-column-assignments), take the outer guard and markers zero, fill all helpers and use either or both endpoint assignments at the proposal. These columns are independent of **all** placement and sign choices. The only possible violations are the local forbidden triples on $X$. The true payload assignment is used solely in this existence argument. All conclusions persist upon removing the private contradiction with unused names fixed.

## Normalization and the exact projection

Fix a proposal and active component. Apply the [leverage deletion](exact-positivity-on-common-matrix-tests-of-the-address.md#delete-columns-of-excessive-leverage) with $`L=B^{4t}`$ on this array cube. For the first collection use just the empty restriction. For the second use all restrictions fixing at most $t$ slots. The number of pairs is bounded by $`2^{O(k^2)}(1+2BN)^t`$, and the charge bound per pair is
```math
             D_Q+\mathrm{poly}(D_Q)(BN+2^{k^2})\,2^{BN}/L .
```
Thus the deleted fraction is at most $`2^{O(k^2)} B^{-2t}`$ since $`1+2BN\le B^2`$ for large $k$. Write $`\Omega`$ for the common remaining set. It is fixed before the placements and signs. At any applicable event $J$, let
```math
          A=\mathbb E{\bf1}_{\Omega\cap J}Q,\qquad
          U={\bf1}_{\Omega\cap J}A^{-1/2}Q A^{-1/2}
```
on the range of $A$. All means use uniform full arrays. If $A$ has rank zero the block vanishes there. Otherwise $`\mathbb E U=I`$ and $`0\preceq U\preceq LI`$.

Use the [exact kernel projection](exact-positivity-on-common-matrix-tests-of-the-address.md#one-exact-projection-for-all-the-leaves), taking the unflipped selected-slot bits as variables and mass $`\mu_b(x)=\mu(x\oplus b)`$. Flipping the selected variables does not increase multilinear degrees. Use the rows from one, all $g$ and all entries of the $Q$ with the indicator of $`\Omega`$ and one-slot-per-group monomials of degree at most $`N-d`$. They are independent of the placement and $b$. Here we need to count from the **omitted** groups. The fraction of the $`B^N`$ columns accounted for by the row count is at most
```math
                 2^{O(k^2)}\sum_{j=d}^N \binom Nj B^{-j}
                     \le 2^{O(k^2)}\,2(N/B)^d .
```
Thus the projection removed from a coordinate vector has norm at most $`B^{-d/4}`$ outside a $`2^{-\Omega(k^3)}`$ fraction. Use the resulting functional $W$ and the uncorrected $`W_0`$ as in that argument. We have, in coordinates $X$,
```math
\begin{aligned}
 \mu(Fp)=0 \text{ through }\deg p\le d
      &\ \Longrightarrow\ W(Fg)=0,\quad W(FQ)=0,\\[0pt]
 |W(h)-W_0(h)| &\le B^{-d/4}2^{O(k^2\log k)}
                   \max_{Y\in\Omega}|h(Y)|.                         \qquad (3)
\end{aligned}
```
The sharper second bound uses (2). The first gives all the required exact zeros. On a normalized block or any of its unit directions the second bound is $`2^{-\Omega(k^3)}`$, even allowing the factor $L$. It therefore suffices to give strict relative margins at nonzero leaves. No lower bound on the nonzero eigenvalues of $A$ is needed.

## The large blocks

For these blocks $J$ fixes nothing. Write $`U_S=\mathbb E[U\chi_S(Y)]`$ for slot masks $S$. Since $`\Omega`$ is already imposed and $U$ vanishes outside it, Fourier expansion gives
```math
              W_0(U)-I=
                    \sum_{\varnothing\ne T\subseteq[N]}
                         \mu(\chi_T)\chi_T(b)\, U_{\sigma(T)} .
```
Here $`\sigma(T)`$ takes the selected slot in every group of $T$. By the graph property the first possible term has size three. Average the squared Frobenius norm first over the signs, then over the placements. Orthogonality and the inclusion probability give
```math
\begin{aligned}
    \mathbb E_{\sigma,b}\|W_0(U)-I\|_F^2
      &=\mathbb E_\sigma\sum_{T\ne\varnothing}
                     \mu(\chi_T)^2\|U_{\sigma(T)}\|_F^2\\[0pt]
      &\le\sum_{j=3}^N B^{-j}\sum_{|S|=j}\|U_S\|_F^2\\[0pt]
      &\le e^2 D_Q^2 \sum_{j=3}^N (\lceil\log L\rceil/B)^j .
\end{aligned}                                                       \qquad (4)
```
Each slot mask on distinct groups is selected with probability $`B^{-j}`$. The last line uses the [entrywise hypercontractive estimate](exact-positivity-on-common-matrix-tests-of-the-address.md#how-many-masks-can-carry-a-large-coefficient) from [O'Donnell, Theorem 9.21](https://www.cs.cmu.edu/~odonnell/papers/Analysis-of-Boolean-Functions-by-Ryan-ODonnell.pdf#page=262). There is no factor for the number of logical masks at a given level, since the sum over slot masks already includes all of them.

As $`\log L=O(k^3)`$ and $`B=\Theta(n/k^6)`$, summing (4) over the large blocks costs $`O(k^{27}n^{-3})\sum_Q D_Q^2=O(1/k)`$. Except with probability $`O(1/k)`$ all the deviations have operator norm at most $`1/2`$. Apply (3) and conjugate back on the original ranges. The null spaces were already zero pointwise on $`\Omega`$. Include the scalar one with these tests, reserving a unit of the budget or increasing the bound by one. This gives $`W(1)\gt0`$.

[AveragingTheActiveEdgeSigns.lean](../lean/AveragingTheActiveEdgeSigns.lean) at `52234318f` checks the literal identity, the orthogonal sign sum and the image count for a given inclusion bound. The earlier Gram lemmas at `9eb2d1a77` and these checks ran on Lean 4.19 with trust zero, standard axioms or none. The graph and analytic arguments are on paper.

## The small blocks and the loss of components

For the additional collection apply the [restriction tree](exact-positivity-on-common-matrix-tests-of-the-address.md#adaptive-restrictions-on-the-selected-slots) with the same threshold $`N^{-3j}`$. The proof only needs $`\log L\le N^2`$ in the coefficient count. Its crossing bound here is
```math
               2^{k^2}\sum_{s=t}^N (4n^{1-\epsilon} N^9/B)^s
                         =2^{-\Omega(k^3)} .
```
Each leaf fixes fewer than $t$ selected slots. Write $`e_J(X)`$ for that event after the flips. If $`\mu(e_J)=0`$, use Cauchy–Schwarz and (3) for $`W(e_J Q)=0`$. Otherwise $`\mu(e_J)\ge 2^{-t}`$ by the integral sign moments. The leading term of $`W_0(U)`$ is $`2^s\mu(e_J)I`$ for $s$ fixed slots. As in the [positive leaf calculation](exact-positivity-on-common-matrix-tests-of-the-address.md#positive-leaves), the relative contribution at $`1\le j\le d`$ is bounded by $`\binom Nj N^{-3j}`$, using $`|\mu(e_J\chi_T)|\le\mu(e_J)`$ by Cauchy–Schwarz at those degrees. At $`j\gt d`$ use $`|\mu(e_J\chi_T)|\le 1`$ by expanding the $s$ fixed signs and using the unit Fourier bound on $`\mu`$. Thus the remaining relative error is at most $`2^t\sum_{j\gt d}N^{-2j}=o(1)`$. The error in (3) is also negligible relative to $`2^{-t}`$. Sum the leaves. Division by $`W(1)`$ now proves (1).

For a fixed proposal and coins, choose separate witnesses of this calculation for each possible active component. For each such choice the columns, budgets and deletions were independent of **every** placement and sign. Success of its sufficient conditions is therefore an event on its own independent placement and signs. This requires the common collections even if the final test selects from them adaptively. Failure of half or more of the $q$ components costs at most $`2^q O(1/k)^{q/2}`$. Take a union over the $`2^{26k}`$ proposals. Include rank failures, then average over the remaining randomness to fix one set of choices with the stated bound. Conditioning on the genuine promise retains the estimate since its probability is bounded below and the old word is unchanged.

This makes the absolute [signed difference](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress) at most $`2^{-\Omega(k^2)}`$ for bounded scores using these feasibility answers alone to distinguish proposals. The large blocks cover the joint squares of all single physical positions when their number fits the budget, or of arbitrary common functions up to the same dimension. The restriction to a common lift still matters. Taking a separate function for every placement, requiring all switches clamped, or using the clauses outside these tests can defeat the argument. The genuine-pair question for unrestricted readers remains open.
