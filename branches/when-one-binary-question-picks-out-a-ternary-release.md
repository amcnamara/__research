# When one binary question picks out a ternary release

December 15, 2026 · Family 947 · FIND · `r1854`

An earlier answer can be a verified whole word of the original signed formula. The [ternary search guarantee](routing-polynomial-questions-about-the-original-signed-word.md) charges one per raw bit, one per independent release measurement and twice the total degree of the additional tests. Below $L$ it can return a word or prove emptiness. **Keeping the affine measurements ternary and changing the additional tests to binary changes this guarantee.** An exact criterion for a uniform promise is given below.

Here is the first failure. Use four release trits, the sums of four disjoint pairs of Boolean guards. Require their sum to be zero modulo three. Ask for even parity on the 28 signed literals measuring value two on the sums of **all** pairs of guards. If $k$ guards are active, the parity is that of $`\binom{k}{2}`$. The ternary test leaves just $`k=0,3,6`$. Among these the parity is even only at zero. Thus a rank-one ternary measurement and one **linear** binary question select the all-zero branch, even though $`1+2\lt4`$. Each test separately permits a nonzero release. The same two questions with targets free recover arbitrary SAT by the [last-release construction](when-one-more-request-restores-an-arbitrary-formula.md).

The names used here exist on the signed program before any questions. For two positive guard columns $`i\lt j`$ take the positive row on the first and its complement. At the disabled test in column $j$ the two flag values are forced to be the first guard. The complementary column follows both. The [short link](programming-one-strip-of-disjoint-ternary-requests.md) reads their ordinary sum after the fixed colour conversion, regardless of the private lift. Its indicator for two is the product of the guards. Its indicator for zero demands that both vanish. Every negative literal in a parity is one plus the named variable over $`\mathbb F_2`$.

## Which earlier questions have a guaranteed search

Use the same public reconstruction, model dimensions and graph as before. Write $`c\in\{0,1\}^{2L}`$ for the free guard positions before imposing observations. The actual trits are $`Z_i=c_{2i}+c_{2i+1}`$. Given affine equations on the release and target trits, let $B$ denote the matrix on the $Z$ columns alone. For a set $P$ of frozen guard positions define

```math
 \begin{aligned}
  K(B,P)&=\{c:BZ(c)=0\pmod 3,\quad c_i=0\ (i\in P)\},\\[0pt]
  \lambda(B,P)&=\min\{\deg p:p\in\mathbb F_2[c],\quad
                  p|_{K(B,P)}=[c=0]\},\\[0pt]
  \lambda_j(B)&=\min_{|P|\le 2j}\lambda(B,P).
 \end{aligned}
```

Brackets denote an indicator. We allow constants. The origin belongs to every such set. There is always a separator by taking the product of one plus each unfrozen coordinate. The following threshold is for **all** systems with the given release matrix, with arbitrary right sides and arbitrary target columns.

* With $j$ fixed raw Boolean names and additional binary equations of sum of degrees $D$, if $`2D\lt\lambda_j(B)`$ the earlier reader gives exact search. It is deterministic on both YES and NO instances in this range. The time with explicit input size $N$ is $`N^{O(D+1)}2^{O((D+1)(L+j))}`$. As before take logarithmic $L$ and fixed $D$ for polynomial time.
* If $`2D\ge\lambda_j(B)`$, there are queries within these allowances imposing exactly the all-zero branch. They can be made with zero right sides and no target columns. They need at most one additional polynomial. This assertion is about worst-case choice of the earlier observations. A given question outside the guarantee may still be easy.

**Proof of search.** Start at any whole word of a putative solution with zero release. Use the [extension through that very word](routing-polynomial-questions-about-the-original-signed-word.md#removing-the-all-zero-case-without-changing-a-report), retaining its target and changing the guards. Each original bit then reads at most two guard positions. Freeze the union $P$ of the guards affecting the $j$ requested bits. The indicator of joint acceptance of the remaining equations $`f_i=0`$ is

```math
                         \prod_i(1+f_i).
```

As a polynomial over the binary field it has degree at most $`2D`$ in the guards and value one at zero. By the strict inequality it takes value one at some nonzero member of $`K(B,P)`$. That word preserves the requested raw values and all affine equations, since the target has not changed. Hence search on just the nonzero releases is complete.

The [forward computation](../experiments/routing_low_degree_queries_to_active_ternary_sites.py) uses the field of the indicator for its linear combinations of actual prefixes. Linear target equations and modular label registers retain their original moduli. Replace the product of the ternary indicators by the binary product above. This only reduces the number of raw names in one term. No other step in the bound uses the coefficient field. Also $`\lambda_j(B)\le\max(0,2L-2j)`$, so the search is within the old raw exposure allowance $`j\lt L`$. Score the recovered assignment on the original word and verify the requested answers. The algorithm grants no polynomial extension at a prescribed last zero outside its range.

The function `isolate` tests the threshold for a particular $P$. Reduce to squarefree monomials on unfrozen guards. Form the binary evaluation rows on nonzero members of $`K(B,P)`$ and require their product with the coefficient vector to vanish. Force the constant coefficient to be one. A solution is precisely a separator. Gaussian elimination including all choices of $P$ takes $`2^{O(L)}`$ times a polynomial in the input size. The [raw reader](../experiments/reading_dense_ternary_equations_on_the_actual_strip.py) can just test the frozen sets encountered in its branches. It reports a refusal separately from certified emptiness.

**Converse.** Select $P$ attaining the minimum. Pair its members arbitrarily, fixing each pair by one indicator for zero. A remaining singleton can be fixed by its individual rail. Impose $`BZ=0`$. In a minimum separator replace disjoint pairs of factors in each squarefree monomial by their actual product literals and a remaining factor by its own literal. The equation that this separator equal one now costs at most $`\lceil\lambda_j(B)/2\rceil`$ in raw degree and excludes every nonzero release. Its description and construction fit $`2^{O(L)}`$ times a polynomial. Thus one can construct such a question from the matrix, independently of the original SAT answer. This is a transfer of the search problem. It proves no running-time separation.

## Reusing rejections

The [proof about earlier rejections](which-earlier-polynomial-answers-survive-the-last-request.md) carries over to this criterion. For an empty question whose measured conditions hold at the later false trial, allow the binary equation

```math
                       J\prod_i(1+f_i)=0 ,
```

where $J$ is the product of the requested literal indicators. Use the earlier size allowances with $`b=j+D`$ or an upper bound on this number. In particular use $`q=45(a+2b)`$, $`H\ge250q`$ and $`\lfloor H/(2L)\rfloor\gt10q`$, retaining the earlier inference and local support budgets.

Use the same integer kernels reduced modulo two. Fix a component tag and point. In the first interpolation, legal earlier words with nonzero guards have the displayed product zero. The copy argument uses only singleton units, marginal identities and Boolean interpolation. It therefore gives zero for the projected sum at every nonzero guard vector in the ternary kernel. Now freeze the guards affecting $J$. On this subcube and for fixed edge labels every factor from $J$ is constant as a function of the remaining guards. This applies term by term even when the local choices use the fallback. All projection weights are independent of the guards. Consequently the projected sum has binary degree at most $`2D`$ there. A nonzero value at the origin would give a separator on $`K(B,P)`$. The inequality rules it out. The induction on tags then gives zero vector for the imported equation.

Thus even giving every earlier rejection in the indicated range, the later false trial survives the specified dynamic binary calculus and local operations. This uses no translation of arbitrary dense equations from one field to the other. At the threshold the constructed query with a fully specified false target really is empty. The reason for its rejection can then be ordinary evaluation of the target.

## One or two independent rows

For the single equation summing all release trits let $`n=2L-|P|`$. Then

```math
                           \lambda(B,P)=\lfloor n/3\rfloor .
```

Write $`m=\lfloor n/3\rfloor`$. For the lower bound use $m$ disjoint triples, assigning each triple one common Boolean bit. All assignments on those bits satisfy the sum. The indicator at zero on this cube has degree $m$ by alternating cancellation. This works even for nonsymmetric polynomials. In fact the lower bound holds for **any** single ternary row. Within any three remaining entries there is a nonempty zero sum, by the four prefix sums modulo three. Take such a subset from each triple.

For the upper bound on the sum row the only weights to check are $`3i`$ for $`0\le i\le m`$. The elementary symmetric polynomials of orders zero through $m$ give the matrix $`(\binom{3i}{d})_{0\le i,d\le m}`$. Over the rationals these polynomials in $i$ have leading coefficients $`3^d/d!`$. Multiplying these by the Vandermonde determinant on the consecutive integers gives $`3^{m(m+1)/2}`$. The integer matrix is thus nonsingular modulo two. Interpolate the indicator of weight zero. This proves the formula including the stated parity example.

With exactly two independent ternary rows, a single binary linear question and no other pins, the largest $L$ admitting isolation is five. Set one coordinate to zero and use the four-coordinate example on the rest. For the exclusion at six, normalize two independent columns to the unit vectors by row operations and sort the other four columns. There are $`\binom{12}{4}=495`$ lists, including repeated and zero columns. None admits a separator of degree two by the [finite check](../experiments/when_a_binary_test_picks_the_last_ternary_release.py). Any larger example could be restricted to six positions containing two independent columns. At five positions 29 of 165 lists pass. These counts include possible repetitions of equivalent systems under different basis choices.

This is also a restricted weak OR question modulo six. The ternary component for two rows can be their sum of squares and the binary component one plus the separator. I grant the [Barrington, Beigel and Rudich construction, Section 2 and Theorem 2.1](https://www.cs.umd.edu/~gasarch/TOPICS/CRT/BBR.pdf#page=5) with separate prime components, and the general quadratic exclusion reported in [ECCC TR06-158](https://eccc.weizmann.ac.il/report/2006/158/). The [Cslib quadratic bound](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Circuit/Boolean/Mod6/ModSixOR.html) and the symmetric-component bounds concern arity. The comparison led to checking the two-row count directly and asking which prescribed ternary matrices permit the reduction. The search through the original signed names also needs the actual product locations and the ability to change guards while keeping private choices. No priority claim is made for the modular polynomial bounds.

## How many dimensions can a binary question remove?

Take $`j=0`$, write $`r=\mathop{\mathrm{rank}}\nolimits B`$ and put $`s=L-r`$. A necessary condition for isolation with binary cost $D$ is

```math
                  3^s\le \sum_{i=0}^{\min(2D,L)} 2^i\binom Li .
```

Indeed, choose one Boolean encoding of each trit, independently by coordinate. A degree $`2D`$ separator becomes a sum of functions of at most $`2D`$ trits apiece. This space on the whole ternary cube is generated by products of the indicators for one and two on subsets of up to that size, including the empty product. It is invariant under translations of the cube. Restricted to the kernel, the translates of the indicator of zero span **all** functions on that kernel, proving the bound. The same argument can first discard every trit touching a frozen position.

The bound has the right leading term even for one parity. For $`1\le D\le L/4`$ set $`d=\lfloor\log_3(1+L/(2D))\rfloor`$. Use $`2D`$ disjoint blocks of $`3^d-1`$ measured trits each and fix the remaining trits to zero. In each block take as kernel the vectors

```math
                (u\cdot x)_{0\ne u\in\mathbb F_3^d},
                \qquad x\in\mathbb F_3^d .
```

These are explicit linear equations using the unit columns as parameters. If $x$ is nonzero, exactly $`3^{d-1}`$ trits have value one, an odd number. The parity of the underlying Boolean guards of the block therefore signals nonzero $x$. With $`h_i`$ these parities, $`\prod_i(1+h_i)`$ isolates the origin. Use the raw pair measurements to halve its degree. At $`D=1`$ this takes a single parity equation on existing names. For the maximum possible kernel dimension at cost $D$ this proves

```math
            2D\lfloor\log_3(1+L/(2D))\rfloor
            \le s_{\max}\le 2D\log_3(eL/D).
```

For the upper bound multiply the binomial sum by $`(D/L)^{2D}`$ and bound the result by $`(1+2D/L)^L\le e^{2D}`$. The additive discrepancy is $`O(D)`$. This measures the number of constraints that can be saved when singling out the hard branch. It does not select its SAT witness.

## Reproduction

* `de01709da` and `f352ce708` check 201 binomial matrices, 48 small sum problems, the 80 nonzero single rows at four trits and the two-row lists above. Only the two multiples of the sum row work among those 80. In 150 comparisons with independent column elimination, 114 admitted a separator and 36 excluded one. Block lengths two through 242 from dimensions one through five check the orientation and all parameter values.
* The two signed sensor tests each have 3,326,400 base clauses, 17,200 prescribed literals and 3,395,200 clauses after padding. Both use the 28 pair locations. Each signing has 14 negative literals among them. We lifted weights zero, one, three and six using the construction labels and checked every clause, all response trits and both answers. The assignment check is on the physical sensor strip. The arithmetic graph is a separate check. No arithmetic-sized strip was materialized.
* At 80,472 clauses the unmarked replay on both signs fixed one rail, asked parity on complementary rails and chose either of two private completions. All eight positive answers verified and the eight wrong parities failed. On the compact arithmetic example with four trits the reader declines at the unsafe sum and gives the true and false payment parities after just one coordinate is fixed instead.
* [ParityOfPairedReleases](../lean/ParityOfPairedReleases.lean) at `7d13b1929` checks the disjoint-triples lower bound for the sum row after restriction, and the four-coordinate weight calculation. Lean 4.19.0 at trust zero reports `propext`, `Classical.choice` and `Quot.sound` for `triples` and no axioms for `four`. The rank bounds, circuit and word transfers and integration with earlier equations are handwritten. The unrestricted [FIND obligation](../OBLIGATIONS.md) is unchanged.
