# Exact positivity on common matrix tests of the address

December 17, 2026. BIAS, family 947, r1876. Working proof.

The [positive lift comparison](one-correction-for-every-common-semidefinite-test-at-a-wrong-address.md) left errors on the clauses. The [exact comparison](exact-zero-on-dense-address-multipliers-and-squares-of-parities.md) left a restriction to squares on parity lists. We can now **meet the clause tests exactly and keep arbitrary positive matrix blocks positive**, with a cost in the size of an individual block. Even an exact feasibility comparison using common rational linear programming lifts fails here. There is no small nonzero objective margin assumption.

## Scope on the genuine pair

Use the [specified signed clauses](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $`c=1`$. Let $`n=\lfloor 2^k/k^3\rfloor`$ be the old arity and fix $`0\lt\epsilon\lt1`$. Use the old lists, placements $`\sigma`$, notation $`X=Y_\sigma`$, guard-zero columns $Y$, arbitrary common signed layout and optional disjoint unique payload from the [placement construction](exact-zero-on-dense-address-multipliers-and-squares-of-parities.md#placement-in-the-actual-old-list). We change the number of slots. Set
```math
        C=\lceil 30/\epsilon\rceil,\qquad B=N^C,\qquad
        N=55M+3,\qquad 3BN\le n/4
```
with $M$ as large as possible. Thus $`n=\Theta(N^{C+1})`$. Keep $d$ from that construction, a sufficiently small positive constant times $N$ rounded down. Put $`t=\lfloor d/100\rfloor`$.

At each proposed address, allow at most $`2^N`$ common matrix functions $Q$ on candidate assignments. Include the scalar one. Each is real symmetric positive semidefinite, of size at most $`D=\lfloor n^{1-\epsilon}\rfloor`$. It suffices that these conditions hold on the columns just specified. Arbitrary entries of the rational matrices on those columns may have numerator and denominator bit lengths up to $`2^N`$. The test also gets a list of at most $`2^N`$ arbitrary common real functions $g$ including one, with no height restriction. Here common has the same meaning as in the [previous test](exact-zero-on-dense-address-multipliers-and-squares-of-parities.md#what-the-test-receives). With the other generating data and coins fixed, count the union over placements. This allows selection from the lists after inspecting the actual signed clauses.

On one old list fixed before the generating draws, except with probability $`2^{-\Omega(N)}`$, at all the proposed addresses there exists a real mass-one functional $P$ on functions of the full assignment with
```math
           P(V_j g f(X))=0,\qquad
           P(H(X)^\top Q H(X))\ge 0 .                              \qquad (1)
```
Here $`V_j`$ is any violation of a printed clause or supplied address constraint, $f$ is any polynomial of degree at most $d$, and $H$ is any real polynomial vector of degree at most $t$ with the dimension of the corresponding block. This includes $`P(Q)\succeq 0`$ in the sense of applying $P$ entrywise. The choices of coefficients need no height bound. As before one may drop the outer contradiction and keep its unused names and markers zero. Use all physical bits of either or both endpoint displays. The trial concerns the clauses and address, with no extra test for two different words on an unsuccessful late draw. No old witness is given to the test.

For instance use a common rational linear programming lift, of polynomial description length, carrying the required statistics of assignments. Require a lift for each candidate assignment before imposing the placement's clause conditions. Take rational lifts of the columns and use each slack as a scalar block. Polynomial bit lengths suffice by choosing a basic feasible point after introducing slacks and splitting free variables, then using determinants. Applying $P$ to the lifts preserves every affine identity and every inequality exactly. In particular literal and clause truth coordinates represented by affine maps get their actual $P$ values. One may impose the tested clause equalities on this common lift. No lifting hypothesis is needed for the direct tests (1).

A common block need not correspond to any parity. For example an arbitrary list of $D$ Boolean functions can give one block by its outer product. Different blocks can be completely unrelated. The restriction is on **joint positivity**, since adding cross terms between different blocks can increase the size of the required block.

## Why both a restriction and a correction are needed

The [Chan, Lee, Raghavendra and Steurer restriction, Lemma 3.5](https://arxiv.org/pdf/1309.0563#page=15), also used in [Part, ECCC TR26-305, Appendix B](https://eccc.weizmann.ac.il/report/2026/305/download/#page=57), approximates scalar marginals by functions of a few bits with errors controlled on Fourier coefficients. At a leaf with zero mass, even a small error of the wrong sign can invalidate (1). A multiplier for a clause can also have either sign and need not be bounded. We use the restriction idea but keep restricting **relative to each new conditional mean** and make exact zeros by an independent projection. One preliminary deletion controls the process on arbitrarily ill-conditioned blocks.

Write $`\mathbb E`$ for uniform expectation on the entire array of $`BN`$ slot bits. Use the real signed mass $`\mu`$ on $N$ selected bits from the [two starting tables](exact-zero-on-dense-address-multipliers-and-squares-of-parities.md#two-small-order-starting-tables). Its total variation is at most $`2^{O(N)}`$. Indeed moments of monomials within the construction are local probabilities and the other monomial values were set to zero. Expand point masses. We recall two features used below.

* $`\mu(V_j p)=0`$ for $`\deg p\le8d`$ on the original selected violations. Every other violation on the columns vanishes identically.
* $`\mu(p^2)\ge0`$ for $`\deg p\le6d`$. If this value is zero, $`\mu(pq)=0`$ for all $`\deg q\le6d`$, by Cauchy–Schwarz.

All $O$ constants can depend on $`\epsilon`$ and the fixed ratio defining $d$. The estimates are for sufficiently large inputs.

## Delete columns of excessive leverage

Put $`L=B^{4t}`$. There is a common subset $`\Omega`$ of the array cube of measure at least $`1/2`$ with the following property. For every block $Q$ and every event $J$ fixing at most $t$ arbitrary slots to specified values, let
```math
                    A=\mathbb E[{\bf1}_{\Omega\cap J}Q].
```
Then for every $`Y\in\Omega\cap J`$,
```math
                              Q(Y)\preceq L A.                       \qquad (2)
```
The mean is unnormalized. This includes the event fixing nothing and the scalar one.

Start with the whole cube and delete one offending column at a time, charging the offending pair $`(Q,J)`$. The range of the sum $S$ of its remaining matrices can only decrease, and each summand is supported in that range. During an interval of constant rank, measure the determinant on this fixed range. It never increases. For a deletion charged here with the same rank afterwards, whiten $S$ on its range. The deleted summand then has an eigenvalue greater than $`L/2^{BN}`$ by failure of (2), and all its eigenvalues are between zero and one. Hence the determinant decreases by a factor at most $`1-L/2^{BN}`$.

The absolute logarithms of the nonzero restricted determinants are at most $`\mathrm{poly}(D)(BN+2^N)`$. The upper bound uses entry sizes and the number of columns. For the lower bound choose at most $D$ summands spanning the range, adding one whenever needed. Their sum has at least one positive principal minor of order the rank. Clearing the denominators in these few matrices gives the claimed logarithmic lower bound on that minor. The determinant on their common span is at least the minor by the sum of the principal minors of that order, and grows on adding the rest. A lower bound on individual input entries alone would not justify this step.

There are at most $D$ strict drops in rank per pair, so the number charged to one pair is at most
```math
              D+\mathrm{poly}(D)(BN+2^N)\,2^{BN}/L .
```
The number of pairs is at most $`2^N(1+2BN)^t`$. Thus the deleted fraction is $`o(1)`$, since $`(1+2BN)^t\le B^{2t}`$ and $`N=o(t\log B)`$. Fix the remaining set before selecting $`\sigma`$.

## How many masks can carry a large coefficient?

For any fixed pair with $`A\ne0`$, work on its range of dimension $r$. Write
```math
     U(Y)={\bf1}_{\Omega\cap J}(Y) A^{-1/2} Q(Y) A^{-1/2},\qquad
     U_S=\mathbb E[U\chi_S].
```
Then $`\mathbb E U=I`$ and $`0\preceq U\preceq LI`$. We call a mask of size $`j\ge1`$ large if $`\|U_S\|_{\mathrm{op}}\gt N^{-3j}`$. The number at level $j$ is at most
```math
                               (D N^9)^j .                            \qquad (3)
```

Here the first level matters. An entrywise count at this level would lose a factor $D$. Write $`M_i=U_{\{i\}}`$ and
```math
                    Z=\sum_i\left(\chi_{\{i\}} M_i-\tfrac12 M_i^2\right).
```
Then $`\mathbb E\,\mathrm{tr}\,\exp Z\le r`$. Indeed condition on all signs but one and use the [Golden–Thompson inequality, formula (1.1)](https://arxiv.org/pdf/1408.2008#page=1) once to take out the corresponding exponential in the trace. Its mean is $`\exp(-M_i^2/2)\cosh M_i\preceq I`$ by diagonalization. Iterate. For positive semidefinite $U$ and symmetric $Z$ we have
```math
             \mathrm{tr}(UZ)\le \mathrm{tr}(U\log U-U)+\mathrm{tr}\,\exp Z .
```
Use scalar $`uv\le u\log u-u+e^v`$ on eigenvalues with the squared overlaps of eigenvectors as weights, taking $`0\log 0=0`$. Taking expectations now gives
```math
               \tfrac12\sum_i\mathrm{tr}(M_i^2)\le r\log L.
```
This proves (3) for $`j=1`$ since $`\log L=O(N\log N)`$.

For $`j\ge2`$ let $u$ be an entry of $U$. We have $`\mathbb E|u|\le1`$ by the diagonal bound for positive matrices and Cauchy–Schwarz, and $`|u|\le L`$. Put $`q=\max(2,\lceil\log L\rceil)`$. Then $`\|u\|_{q/(q-1)}\le L^{1/q}\le e`$. Pair $u$ with its level $j$ projection, use Hölder and apply [Boolean hypercontractivity, O'Donnell, Theorem 9.21](https://www.cs.cmu.edu/~odonnell/papers/Analysis-of-Boolean-Functions-by-Ryan-ODonnell.pdf#page=262) to that projection. Its squared norm at exponent two is at most $`e^2(q-1)^j`$. Summing over entries bounds the sum of squared Frobenius norms at this level. Now $`r^2\le D^j`$ and $`q=O(N\log N)`$ give (3).

## Adaptive restrictions on the selected slots

For each block start with $J$ empty of restrictions. At a node with $`A=0`$ stop. Otherwise if any large mask is supported on the **still unfixed selected slots**, choose one and branch on all assignments to it. Stop when there is none. We show that with probability $`1-2^{-\Omega(N)}`$ over the uniform placement, **every** path for **every** block fixes fewer than $t$ positions. We only need the estimates up to the first crossing.

For a fixed path of disjoint masks requiring $s$ selected slots, the probability of containment is at most $`B^{-s}`$. Two different slots in one group give probability zero. Before crossing, every node is determined by its earlier masks and values and the given block. Enumerate extensions by (3), even ones that would not be chosen. Include $`2^s`$ assignments and at most $`2^s`$ compositions of the length. The probability of a crossing is at most
```math
                 2^N\sum_{s=t}^N (4D N^9/B)^s=2^{-\Omega(N)}.        \qquad (4)
```
Indeed $`D/B=O(N^{1-(C+1)\epsilon})`$ and $`C\epsilon\ge30`$. This enumeration does not assume the unexposed positions are still uniform after a choice made by examining the placement.

## One exact projection for all the leaves

Use $`\theta(x)=(-1)^{N-\sum_i x_i}`$ and $`G_\sigma(Y)=\theta(Y_\sigma)\mu(Y_\sigma)`$ as in [the alternating coefficient argument](exact-zero-on-dense-address-multipliers-and-squares-of-parities.md#using-an-alternating-top-coefficient). Retain the uniform version
```math
               L_\tau(F)=(-1)^N 2^N\mathbb E[\chi_\tau F] .
```
For each monomial $`Y_A`$ on at most $`N-d`$ slots from distinct groups and each $b$ equal to one, a $g$ or an entry of any $Q$, include the row
```math
                  \big(L_\tau({\bf1}_\Omega Y_A b)\big)_\tau .
```
These rows, including the deletion, do not depend on $`\sigma`$. Their number is at most $`2^{O(N)} B^{N-d}`$. Let $`\Pi`$ be orthogonal projection onto their span and take $`c=(I-\Pi)e_\sigma`$. By the trace of $`\Pi`$, except on a $`2^{-\Omega(N)}`$ fraction of the placements,
```math
                      \|c-e_\sigma\|_2\le B^{-d/4}.                   \qquad (5)
```
Define the unnormalized signed table
```math
               W(f)=\sum_\tau c_\tau L_\tau({\bf1}_\Omega G_\sigma f).
```
By the coefficient formula, whenever $`\mu(Fp)=0`$ through $`\deg p\le d`$, the polynomial $`G_\sigma F(Y_\sigma)`$ has degree less than $`N-d`$ on those slots. Therefore
```math
                              W(b F(X))=0                           \qquad (6)
```
**exactly**, including at the zero leaves. This proves the equalities in (1).

Write $`W_0`$ for the same expression with $`e_\sigma`$ in place of $c$. It integrates the selected signed masses and independent uniform remaining bits, keeping the indicator of $`\Omega`$. Orthogonality of the distinct characters $`\chi_\tau`$ and (5) yield
```math
          |W(f)-W_0(f)|\le B^{-d/4}2^{O(N)}\max_{Y\in\Omega}|f(Y)|.      \qquad (7)
```
No small singular value of the equation matrix appears. [AnExactCorrectionForEachPositiveBlock.lean](../lean/AnExactCorrectionForEachPositiveBlock.lean) at `f20dfa90a` proves the trace bound for the exception count, exact annihilation and the comparison with a positive margin from an orthonormal basis and a bound on the squared column sum. Lean 4.19, trust zero, standard axioms. The choice of rows, the Fourier bounds and the application are mathematical arguments here.

## Control relative to the local squared norm

We explain why arbitrarily tiny positive eigenvalues do not change the decision. First, for any scalar polynomial $F$ of degree at most $`2t`$ on $X$, there is a representative $`\tilde F`$ with
```math
       \deg\tilde F\le 14t,\qquad
       \mu((F-\tilde F)^2)=0,\qquad
       \|\tilde F\|_\infty^2\le 2^{O(N)}\mu(F^2).                     \qquad (8)
```
To see this use the [closed-set components of the starting table](when-all-the-fields-share-their-quadratics-on-a-proposed-address.md#what-a-low-degree-zero-means). A term on $s$ groups has closure on at most $`7s`$ groups. Indeed the minimizing row set has fewer than $`4s`$ rows for positive $s$ by the expansion inequality, and adds at most three halves as many groups. The empty set has empty closure.

Sum the components of all terms at each index. On legal assignments of that index, express the component by its table in the one-hot indicators, one product per record. The resulting polynomial represents the component, since its value on legal assignments is unchanged. To apply the projection after this expansion one can enlarge the domain to the closure of the index. Projection of the lifted function back to the original closed sets gives the same components by the two-way elimination property. Sum these representatives. This gives the degree bound and zero squared difference. The sum of the component squared norms is $`\mu(F^2)`$. There are at most $`2^M`$ indices and $`29^M`$ records per index. The uniform real projection on a legal record weights it by at least $`2^{-O(N)}`$, by its product of bounded positive row and site factors. This gives the sup bound even outside the one-hot assignments. All closures and unions of term supports needed for these inner products are within the starting budget.

Consider a leaf of the restriction for $Q$ with event $J$ and $`s\lt t`$ fixed slots. Put $`e(X)={\bf1}_J`$. A leaf with $`A=0`$ has $`Q=0`$ throughout $`\Omega\cap J`$ by positivity. At every other leaf use the matrix $U$ defined above and put
```math
                      F=e A^{1/2} H,\qquad p=\mu(\|F\|_2^2).
```
Choose an orthonormal basis of the range of $A$ in this formula. Then $`p\ge0`$. Apply (8) to the entries, giving $`\|\tilde F\|_2^2\le 2^{O(N)}p`$ everywhere. Within $`\Omega`$,
```math
                       e H^\top Q H=F^\top U F .
```
We can replace $F$ by $`\tilde F`$ inside $W$ on the right **without error**. Every difference term has a factor $`F_i-\tilde F_i`$ of zero squared norm, an entry of $Q$ with constant coefficients, the event $e$, and another polynomial of degree at most $`14t`$. The indicator of $`\Omega`$ is already imposed in $W$. Multiplying by any further polynomial through degree $d$ still gives zero under $`\mu`$ for the selected factors by Cauchy–Schwarz, since $`15t+d\le 6d`$. Use (6). In particular the value is zero when $`p=0`$. Also $`\mu(e\|\tilde F\|_2^2)=p`$ by the same zero-norm identity and $`eF=F`$.

## Positive leaves

Suppose $`p\gt0`$. For $x$ extending the fixed values at the leaf, the mean of $U$ conditional on the selected bits being $x$ is
```math
                  2^s\left(I+\sum_{\varnothing\ne S\subseteq\sigma
                                \setminus\mathrm{dom}(J)} U_S\chi_S(x)\right).
```
At other $x$ it is zero. This follows by ordinary Fourier expansion. Masks differing on fixed coordinates have coefficients related by the corresponding fixed signs. The factor $`2^s`$ uses the fact that $A$ was an unnormalized mean. All the $`U_S`$ displayed in the sum satisfy $`\|U_S\|_{\mathrm{op}}\le N^{-3|S|}`$ by the stopping test.

The leading contribution to $`W_0(\tilde F^\top U\tilde F)`$ is $`2^s p`$. After taking out $`2^s`$, a term with $`|S|\le d`$ has absolute value at most $`\|U_S\|_{\mathrm{op}}p`$. Diagonalize $`U_S`$ and use Cauchy–Schwarz on each transformed entry multiplied by $e$, with and without $`\chi_S`$. Their squared norms agree and the degrees fit. For $`|S|\gt d`$ use the sup bound in (8) and total variation of $`\mu`$, giving $`2^{O(N)}\|U_S\|_{\mathrm{op}}p`$. The combined relative error is bounded by
```math
          (1+N^{-3})^N-1+2^{O(N)}2^N N^{-3d}=o(1).
```
Finally (7) costs at most $`B^{-d/4}2^{O(N)}L p=o(p)`$ by (2) and $`4t\lt d/4`$. Thus the **actual** value under $W$ is strictly positive. Summing leaves gives positivity in (1) for every block. For the scalar one the root expectation on $`\Omega`$ is at least $`1/2`$ before whitening. To see strict positivity of $`W(1)`$ directly even if that block branches, put $`H=1`$. Leaves with $`A=0`$ cannot occur for the scalar one if every event of this tree meets $`\Omega`$. In fact the deleted measure is at most $`B^{-2t}2^{O(N)}`$, smaller than $`2^{-t}`$, by the deletion count. Every leaf therefore has $`A\gt0`$, and $`\sum_J\mu({\bf1}_J)=1`$ ensures at least one positive $p$. Normalize by $`W(1)`$ to obtain $P$.

## What the decision can use

The probability bound pays for (4), (5), rank on the free bits and a union over all $`2^{26k}`$ proposals. Since $N$ is a fixed positive power of $n$ up to constants, this gives $`2^{-\Omega(N)}`$ after averaging over the other generator draws and fixing one placement in advance. As the true old word is independent of that placement, the same bound holds conditional on the genuine promise of probability bounded below. In particular a bounded score using the proposal through these feasibility decisions alone has [signed difference](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress) of absolute value at most $`2^{-\Omega(N)}`$. The same coins can be used at both addresses. This includes testing a **zero** optimum in the common linear programming comparison, since there is a feasible point with zero tested violation. No condition on how a solver chooses among optima follows.

The factor $`D/B`$ in (4) prevents concluding the same for a single block of size $n$ or larger. The common placement budget still matters even for scalar tests. One can charge the first violated clause using a separate function for each placement, or read the old list directly. This exercise supplies no bound against those operations and no answer to the unrestricted class question.
