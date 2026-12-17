# Reusing a skew minor when each view misses a different row

December 17, 2026. BIAS, family 947, r1880.

**Each row of pins may be hidden from a different operation.** On the actual signed problem at $c=1$, arbitrary local choices of subspaces followed by one public determinant still give negligible signed signal in the model below. One can allow sums of these terms, arbitrary matrix sizes and all interactions among the resulting columns in the matrix. In particular the result holds if **every index of a principal determinant independently chooses which row to omit** in its selection function. There is no shared missing row, probe bound inside a view or protocol to compute the determinant assumed.

The point is a closure property of the right-hand Gram matrix. Its entries are again minors of a skew unitary, with a reversal of the second copy. The closure allows the successive Cauchy steps of a cylinder argument even when the test is not given as a product of cylinder functions.

Use $`n=\lfloor 2^k/k^3\rfloor`$ old positions. The row count $p$ can reach

```math
                    p=\lfloor k-5\log_2 k-\omega(k)\rfloor ,           \qquad (1)
```

where $`\omega(k)\to\infty`$ arbitrarily slowly, for example # Reusing a skew minor when each view misses a different row

December 17, 2026. BIAS, family 947, r1880.

**Each row of pins may be hidden from a different operation.** On the actual signed problem at $c=1$, arbitrary local choices of subspaces followed by one public determinant still give negligible signed signal in the model below. One can allow sums of these terms, arbitrary matrix sizes and all interactions among the resulting columns in the matrix. In particular the result holds if **every index of a principal determinant independently chooses which row to omit** in its selection function. There is no shared missing row, probe bound inside a view or protocol to compute the determinant assumed.

The point is a closure property of the right-hand Gram matrix. Its entries are again minors of a skew unitary, with a reversal of the second copy. The closure allows the successive Cauchy steps of a cylinder argument even when the test is not given as a product of cylinder functions.

Use $`n=\lfloor 2^k/k^3\rfloor`$ old positions. The row count $p$ can reach

```math
                    p=\lfloor k-5\log_2 k-\omega(k)\rfloor ,           \qquad (1)
```

where $`\omega(k)\to\infty`$ arbitrarily slowly, \lceil\log_2\log_2 k\rceil`$. Use $`\omega=o(k)`$. A linear-cost product construction takes this much of the available length. The coefficient five is forced for this particular box estimate with equal independent binary lists, by the supervisor's shortest-list test below. There is no claim it limits all methods.

A separate boundary concerns arbitrary **Pfaffian order**. The bound still works if each individual selection rule sees fewer than half the rows. Allowing half when $p$ is even suffices to bypass the bound on these inputs. Pairing of indices, parity of list lengths and ordering are material assumptions.

## The contraction step

Use independent uniform inputs $`X_1,\ldots,X_p`$ in finite sets. For a complex function $F$, put $`q=2^p`$ and write

```math
   \mathcal B(F)^q =
     \mathbb E_{X^0,X^1}\prod_{\alpha\in\{0,1\}^p}
             \mathcal C^{|\alpha|} F(X_1^{\alpha_1},\ldots,X_p^{\alpha_p}),
              \qquad \mathcal C z=\overline z .
```

This is nonnegative by summing out a last pair of copies as a squared modulus. Consider a public complex skew contraction $A$ on the direct sum of $p$ fixed coordinate spaces. On the $i$-th space choose a matrix $`T_i(X_{-i})`$ with operator norm at most one, using all inputs except $X_i$. Columns are indexed locally and their number is even, possibly zero, allowed to vary with the view. Set $`T=\bigoplus_i T_i`$ in group order and $`G=\mathop{\mathrm{Pf}}(T^\top A T)`$. We claim

```math
                    |\mathbb E F G|\le \mathcal B(F).                  \qquad (2)
```

Arbitrary local scalar factors of modulus at most one may be multiplied into $G$. Each can be realized by adjoining a two-dimensional skew block with upper entry one, and multiplying a single selected column by that scalar. Products of the tests are allowed. Take the direct sum and move whole even lists past one another.

A principal determinant of a contraction with arbitrary index tests as in the opening is included. Interleave its two copies as in the [ordinary determinant embedding](when-two-inputs-can-select-a-minor-at-the-real-address.md#claim-and-cost) and move each pair to the group for a row its test misses. A selection is a coordinate inclusion. More generally use left and right column contractions chosen separately by views in the determinant of a compression. Each view contributes the same number of left and right columns in the paired version. The skew conversion uses the conjugated left map for the sesquilinear convention. Group the pairs in the same order on both sides of the determinant.

### The Gram entry on unequal choices

Use [the grouped split](how-many-pins-must-meet-in-the-genuine-signed-cut.md#one-observation-about-a-skew-minor) between the first view and all later ones. Add unused dimensions with zero selected columns to make the matrix unitary. Write

```math
       \begin{pmatrix}P&C\\-C^\top&Q\end{pmatrix},\qquad
       C=U\Sigma V^\top,\qquad Z=V\Sigma V^*=(I-QQ^*)^{1/2} .
```

$U$ and $V$ have orthonormal columns, and $\Sigma$ lists positive singular values. Use the same exterior expansion with general columns. On the right take any contraction $S$ from local columns into that side. The internal two-form has matrix $`S^\top Q S`$ and the cross vectors on that side are columns of $`S^\top V`$. For a set $I$ of cross columns let $`R_I(S)`$ be the top coefficient of the internal exterior exponential wedged with these columns in order, times $`\prod_{i\in I}\sqrt{\Sigma_{ii}}`$. Put the shuffle sign on the left. The resulting scalar is a sum of products of left and right entries, equivalently a Hilbert inner product after conjugating the left vector.

For two choices $`S,S'`$ with possibly different lengths, the kernel

```math
     \sum_I R_I(S)\overline{R_I(S')}
        =\mathop{\mathrm{Pf}}\left[
             (S\oplus\overline{S'}J)^\top D(Q)
                              (S\oplus\overline{S'}J)\right],           \qquad (3)
```

where $J$ reverses the second column list and

```math
                 D(Q)=\begin{pmatrix}Q&Z\\-Z^\top&-\overline Q\end{pmatrix}
```

is skew unitary. For the opposite inner-product convention exchange $S$ and $`S'`$. To see (3), first omit $J$. For $`j=|I|`$ and second length $`l'=j+2a`$, the two-form expansion gives sign $`(-1)^{\binom j2+a}`$ from the shuffle and the minus in the second diagonal block. This equals $`(-1)^{\binom{l'}2}`$, independent of $j$. If the lengths have opposite parity both sides vanish. Reversing the second list cancels the sign exactly. In the supervisor's check, take $Q$ of order two with upper entry one and zero cross matrix. For empty versus both columns the inner product is one but the unreversed Pfaffian is minus one.

A diagonal Gram value is at most one since the compression in (3) is contractive. Use the same reasoning on the other side of the split. Formula (3) is the additional fact needed beyond this norm estimate. In particular a separate choice of singular vectors for every input would not justify using a *common* Gram kernel.

### Iteration

Write $`x=X_1`$ and $y$ for the rest. By construction $`G(x,y)=\langle L(y),R(x,y)\rangle`$ for vectors of norm at most one. Move the $x$ average inside. Cauchy bounds the squared correlation by

```math
       \mathbb E_y\left\|\mathbb E_x F(x,y)R(x,y)\right\|^2
         =\mathbb E_{y,x,x'} F(x,y)\overline{F(x',y)}
                               \sum_I R_I(x,y)\overline{R_I(x',y)}.
```

For fixed $`x,x'`$ use (3). The first copy of the right columns and the reversed conjugate of the second are still made of even lists. Bring the two lists of each remaining view together, moving whole lists for free. On the respective copies of the ambient spaces this is again blockwise compression by contractions, each missing its own new row. The ambient matrix and its ordering are independent of $y$. This property survives all subsequent doublings.

Now average the bound for $`p-1`$ rows over $`x,x'`$ and use the power mean inequality to move this average under the $`2^{p-1}`$-th root. The integrand function is $`F(x,y)\overline{F(x',y)}`$. This is precisely the next box average. At one row the test is constant, and its mean bound is the modulus of the mean of $F$. This proves (2). [Lean 4.19](../lean/ReusingTheRightHandGramAtEveryHiddenRow.lean) checks `reversal`, the unnormalized vector inequality `fold` with the other order of the conjugation, and the numerical estimate `budget` below. The [earlier block identities](../lean/CompletingBothSidesOfASkewMinor.lean) enter through $`D(Q)`$. The exterior expansion and iteration are written arguments.

## Index orders and the half-row threshold

If a Pfaffian's tests are already grouped by a missing row, parity of a group's size can vary. Split into at most $`2^p`$ patterns of group parities and discard patterns with odd total. In each local map disable the selected columns on a parity mismatch and multiply by the local validity indicator. For a prescribed odd group append a dummy column and pair all the dummy columns in fixed skew blocks of upper entry one. On a mismatch take a zero-column map instead, so every list always has even length. The dummy shuffle sign on a matching pattern depends only on that pattern and can be removed. This proves (2) with factor at most $`2^p`$ in this grouped case.

Now suppose an arbitrarily ordered principal Pfaffian has each index selected by a predicate of strictly fewer than $`p/2`$ rows. Group by any missing row per index. The inversion sign for each pair of indices is a function of fewer than $p$ rows. Include it as a scalar factor at a missing row, keeping the same $`2^p`$ bound. This applies also to products by joining before grouping. A noncontractive matrix can be included at the [usual scalar charge](when-two-inputs-can-select-a-minor-at-the-real-address.md#two-bounds-for-a-contraction) by adding constant selected columns. This use of the charge refers to principal selections. All local maps in (2) are contractions.

## A product of linear cost in the row count

For the [signed generator](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) take

```math
            l=\lceil\log_2 p\rceil,\qquad r=80l,\qquad
            B=\left\lfloor n/(8pr)\right\rfloor .
```

There are $B$ independent blocks of $p$ rows of $r$ independent pins each. View $i$ omits row $i$ in every block. Pin the bits by proper padded clauses. In each block form the $r$-bit state $A$ initially equal to the first row. At each further row $X$ replace the state by

```math
                   A'_i=X_i\,L_i(A),\qquad 1\le i\le r ,
```

over the binary field. Each $`L_i`$ is an XOR of seven earlier coordinates, allowing repetitions. Simplify the repetitions first, use a new XOR output per binary addition and a new AND output per product. The parity support has odd size and is nonempty. Use complete gates on distinct positions and pad short clauses on distinct other sites with all signs. Each block uses at most $`pr+7(p-1)r`$ old positions. Pin any unspent positions. All old words are unique and every sign choice at the pins gives an actual source. Let $V$ contain all the final $`rB`$ outputs. This vector is linear in each of the $p$ rows separately and so summing the outputs over all corners equals $V$ evaluated at the row differences. The differences are again independent uniform bits.

Here is a deterministic choice of the $`L_i`$ making the zero-output probability per block at most $`2^{-l}`$. Temporarily sample their seven indices independently uniformly with replacement. If the current state has weight $`w\ge r/8`$, a new bit is one with probability

```math
            \frac{1-(1-2w/r)^7}{4}\ge\frac{1-(3/4)^7}{4}\gt 1/5.
```

Conditional on that state, the new bits are independent over the joint design and input draw. The first row is already independent with probability one half. Thus at each step the chance of the first weight below $`10l`$ is at most $`2^{10l}(9/10)^{80l}`$ by Markov applied to two to the negative weight. The union over the $p$ steps costs at most $`2^{-l}`$ since $`p\le2^l`$ and $`2^{12}(9/10)^{80}\lt1`$.

At each stage keep the exact subprobabilities of the $`2^r`$ states reached without earlier failure. Fix one list of seven indices at a time minimizing the expected mass first lost in that stage. Given each current state the conditional distribution of the new weight is a sum of independent Bernoulli variables. Use probabilities zero or one half at fixed lists and the displayed formula at the others. Each minimization over $`r^7`$ choices costs a polynomial in $`p,2^r`$, and after fixing a stage enumerate all next rows for each current state, dropping failures. All probabilities are rational of polynomial bit length. The expected loss bound is thus achieved by a fixed deterministic circuit. Use the same circuit in independent blocks. The probability that the sum of the corner vectors vanishes is bounded by

```math
                \theta\le 2^{-lB},\qquad lB=\Omega(n/p).                 \qquad (4)
```

This uses no unproved assumption on finite-field multiplication cost. It saves a factor over multiplying the long polynomial strings by direct convolution.

## Charging the actual score

Grant [the separate views proof at `a9b394b66`](when-the-printed-address-reader-combines-overlapping-views.md#the-calculation-with-a-lookup-chosen-after-the-measurements), including its request order and hidden-table convention. There are $b$ communication bits from speakers missing one row, $e$ public reply bits and at most $`2^d`$ ordered lists of requests per communication string. Requests can depend on the fresh measurement matrix and on earlier messages and replies. Each fixed request list must have answers independent of that matrix at fixed row values and exterior. Grant arbitrary work to build such a table, even from the old solution. At fixed public history, all local maps of (2) may use that history. The only new cost is a bound $\Lambda$ on the coefficient mass of a sum of tests (2) representing a **parity sign of the reported bits** on the fixed transcript. Use one representation for all row values at this fixed exterior and history, including replacement and fallback. Include the code bits and charge any validity decision. We only need parities used in scoring, with any necessary normalization or $`2^p`$ grouping cost included in $\Lambda$.

Write $`j_0=O_h(k)`$ for the correction-code length including support and truth table. For each proposed code reserve one untouched affine measurement per measured bit, avoiding every indicated tap and copy. Freeze all data except the pin matrix $X$ and the coefficient matrix $U$ of these reserved chains on $V$. As in the [physical argument](how-many-pins-must-meet-in-the-genuine-signed-cut.md#three-lists-without-joint-tests), $U$ is uniform independent of $X$, with $`26k`$ rows. At a fixed proposed address the correction readings and eligibility can be evaluated independently of $U$ at fixed $X$. No averaging conditioned on the returned code is used. In the genuine experiment the measured address is $`Z_0(X)+UV(X)`$.

Let $`\Delta_X`$ denote the mean signed genuine score less the mean signed substituted score on the same procedure, coefficients and coins at each $X$. Score zero for repeated hits. Then

```math
         \mathbb E_X|\Delta_X|
           \le 2^{j_0}(2^{26k}-1)
                \Lambda\,2^{b+(1-1/q)e}(2^d\theta)^{1/q} .               \qquad (5)
```

Indeed choose a sign at each $X$ before $U$ to orient the difference. Expand over proposed codes and addresses and nonzero address frequencies $a$. The code-match indicator is a Walsh average at cost one in absolute coefficients, and each character of it times the changed-mask sign is one parity of the output. Put $`f_U(X)=(-1)^{a^\top U V(X)}`$. The remaining scalar $A(X)$ including orientation and correction sign is bounded by one, real and independent of $U$.

For each fixed communication and reply history test the prescribed messages locally. At a fixed request list $s$ the reply indicator $`I_{s,v}(X)`$ for string $v$ is independent of $U$. Test the local messages as missing-row scalar factors in (2). With the actual list at this $U$, each history costs at most $`\Lambda\mathcal B(A I_{s,v} f_U)`$ in absolute mean. To bound the sum of the $q$-th powers, include all possible lists and average over $U$ first for each fixed list. Its character product cancels unless the corner sum in (4) vanishes. The sum over reply strings costs one inside that exceptional event since at a fixed list the indicators are disjoint even on a single corner. This gives $`2^{b+d}\theta`$ before taking roots for the box terms. Hölder over the $`2^{b+e}`$ histories and the uniform matrix, then the character counts and address normalization, give (5).

In (1),

```math
              lB/q=\Omega(n/(p2^p))=\Omega(k\,2^{\omega(k)}) .
```

For example $`d\le lB/2`$ and $`b+e+\log_2\Lambda\le lB/(4q)`$ give a bound smaller than every fixed inverse polynomial in $m$. This handles arbitrary polynomial total price. As in the [transfer to the genuine pair](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair), the sufficient guarantee would imply $`|\Delta_X|\ge m^{-1}`$ for every pin matrix. There is thus a genuine counterinstance to such a guarantee under the stated access restriction. In the parity output case it suffices to multiply just the mask signs on actually changing cells, at most $`2k\cdot 2^{\lceil\log_2 k^2\rceil}=O(k^3)`$ of them, and the code signs. Tests on separate output bits with coefficient mass one can be joined by direct sums. No use of $U$-dependent data is permitted in a factor outside the box step unless paid as in (5).

## What remains possible

The lost factor $q$ in (5) has a concrete limit in this method. For any real sign $F$ on independent uniform binary lists with lengths $`L_i`$, and $`p\ge2`$, we have

```math
                   \mathcal B(F)^q\ge2^{-\min_i L_i}.
```

As the supervisor pointed out, sum a list other than a shortest one last to get a square. If both copies of the shortest list agree, all factors in the inner product of signs occur twice and the square is one. Keeping that event proves the bound. Thus obtaining superpolynomial savings **from this norm bound** needs $`\min_i L_i\gg k\,2^p`$ in the sense of a diverging ratio. Even ignoring all implementation gates, $`p\min_i L_i\le n`$. For $`p\sim k`$ this requires $`k-p-5\log_2 k\to+\infty`$. This is a limitation of the estimate alone.

Conversely, take the canonical signed order of the pinned construction, with even $p$. Compute the true measured bits from the pins and report a coordinate of disagreement, using a fixed default if the candidate has no change. This is a direct polynomial computation, with ordinary parse checks and a cap off promise. Its joint response at a fixed proposal and code is a bounded function of the $`26k`$ true bits and public exterior. Hence it has a Walsh expansion of absolute price at most $`m^{26}`$.

Each character is a binary linear combination in the exponent of old gate readings and constants. Up to the middle row each reading depends only on the first half. After the middle, every later reading *within a product block* is, for fixed second half, a linear form in the $r$ middle state bits or a bit of the second half itself. This includes the XOR intermediates within a step. Expand in that basis. Thus the exponent is an XOR of polynomially many products of one Boolean function of the first half and one of the second, with constants permitted. Each product sign has an interleaved principal Pfaffian of price one on four indices. Put upper entries one on the pair $`\{1,3\}`$ and the pair $`\{2,4\}`$, zero elsewhere. Select those two pairs by the respective functions. The sign is negative precisely at a crossing of both selected pairs. Join by direct sums. This uses exactly the permission to interleave unpaired indices assigned to different views. It gives the stated half-row boundary at polynomial joint price on these easy inputs.

The [finite check](../experiments/checking_the_reversed_copy_in_a_ternary_address_minor.py) verifies 1,024 Gram entries on different column choices, including empty lists and complex rotations. Dropping the copy reversal changes 160 values, 80 on unequal lengths. It also checks all 262,144 pairs of row samples on a small three-row circuit, with 163,328 zero differences, and 4,096 inputs of a four-row middle split. The asymptotic probability estimate is a written argument.

For comparison, [Schechtman, Shraibman and Lee, Definition 4 and Theorem 5](https://www.weizmann.ac.il/math/gideon/sites/math.gideon/files/uploads/nof_quantum.pdf#page=4) price an approximate multiparty norm using a common product decomposition. We have not assumed or derived such a decomposition for the minor. The [earlier cylinder calculation](when-the-printed-address-reader-combines-overlapping-views.md) gives the hidden-table and reservation accounting once (2) is known. The new object used in that step is the common off-diagonal Gram contraction (3). This proposal does not exclude unrestricted quantum or classical communication, or ordinary direct search on general old formulas. Priority remains open.
