# How many old parities can select a minor of the genuine cut?

December 17, 2026. BIAS, family 947, r1880.

**There is a direct obstruction on the reported cut even with an unbounded number of rows, arbitrary complex entries and unlimited repetitions of each test.** A test can read an arbitrary parity of the varying old signs. The price below counts *different* tests inside one selected minor. It also controls sums of minors with different tests in every summand. With a fixed polynomial degree for the old measurements as functions of the pins, the order of the required count for the joint response is sharp. The result concerns a restricted reader. It imposes no certificate obligation on its success probability.

## Experiment and claim

Use the [signed family](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $c=1$, $`m=2^k`$, and write $`m_0=\lfloor m/k^3\rfloor`$. Take $n$ variable pins $Y$ in the old input. Include separate old positions for all squarefree monomials in $Y$ through degree $s$, taking also a pinned one for degree zero. Call this vector $`V(Y)`$, of length

```math
                 D=\sum_{i=0}^s {n\choose i}\le m_0 .
```

Use the pin itself at degree one. At larger degrees use one complete AND with two distinct inputs per new position, removing the last factor in the first input. Pin all remaining positions. Pad each short clause with all signs on distinct other names. This is a uniquely solved proper source, varying only literal signs in the pins. Keep layout, ordering, old graph, extra signing and private core fixed across the variants. Draw the full measurements including all intermediate positions and the subsequent generator data as in the [two scores](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores). Write $`\Delta_Y`$ for mean genuine score less mean substituted score on the same prints and reporting tapes. In particular use zero for repeated hits as there. No test is given the genuine address.

Use parameters with $`D=\Theta(m_0)`$, $`2\le s\le n/2`$, and an integer $t$ with $`k=o(t)`$ and $`t\log t=o(n/s)`$. Two choices will be useful.

* For any fixed $`s\ge2`$, take $n$ largest with $`D\le m_0`$ and $`t=\lceil n/\log^2 n\rceil`$.
* Take $`s=\lfloor k/(\log_2 k+2\log_2\log_2 k)\rfloor`$, again $n$ largest, and $`t=\lceil k\sqrt{\log_2 k}\rceil`$. Here $`n=\Theta(k^2\log k)`$. Indeed $`D^{1/s}=\Theta(n/s)`$ and $`m_0^{1/s}=\Theta(k\log^2 k)`$. Increasing $n$ by one increases the sum by at most a factor two.

Fix all data except $Y$, including the shared tape. Fix a proposed address and a proposed exact code for correction support and table, with the correction size $h$ fixed. Use the ordinary parity **sign on the proposed physical change**, multiplied by the indicator the reader actually outputs that code. Call this joint response $G$. It is bounded by one. No restriction is placed on the computation of coefficients, supports or wiring from the fixed data. Require the following representation as a function of $Y$ throughout the generation experiment, including unsuccessful draws. This is a hypothesis on functions. It need not be possible to find their representations efficiently.

1. Use a finite sum of terms, each a scalar times a principal determinant $`\det A[S,S]`$. Each index belongs to $S$ according to a binary affine function of $Y$. Repetitions and constants are free. The number of distinct nonconstant tests in one term is at most $`\eta D/n`$, for a sufficiently small absolute $`\eta\gt0`$.
2. When $`s\ge3`$, also allow principal Pfaffians of complex skew matrices in any orders, with the same counting rule. Take the odd Pfaffian to be zero and the empty value to be one.
3. For determinant terms charge the absolute scalar times $`\prod_j\max(1,\sigma_j(A))`$, using all singular values. For Pfaffians use the square root of that product. Require total charge at most $`\exp(o(t))`$. Allow arbitrary finite matrix size.

Then

```math
                  \mathbb E_Y|\Delta_Y|\le \exp(-\Omega(t)) .             \qquad (1)
```

The absolute value comes **after** the signed comparison for each pinning. The [sufficient larger constant on every genuine input](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) would instead imply $`|\Delta_Y|\ge m^{-1}`$ on every pinning. Thus this class cannot give that guarantee. The claim also holds for arbitrary $G$ described by at most $`\eta D`$ bits from any one fixed dictionary for the frozen exterior independent of the reserved measurement below. A product of the two kinds of response is allowed if the description factor has modulus at most one.

One can instead impose budgets per output bit. The joint function uses $`O_h(k^4)`$ bits of the dense mask and code by the [physical count](cancelling-the-private-prefixes-on-an-xor-of-majorities.md#a-single-prime-power-in-the-reporting-circuit). Multiply mask signs and code literal indicators by block diagonal sums. Products multiply charge and add the upper bounds on distinct tests, so divide the two budgets on test count and log charge by the number of bits used. With Pfaffians allowed one can embed determinants by [interleaving the two copies](when-two-inputs-can-select-a-minor-at-the-real-address.md#claim-and-cost). The budgets can also apply directly to the joint function even when its individual parts have no short description.

## A large bias against a specified function

Grant [Ben-Eliezer, Hod and Lovett, ECCC TR08-080 revision 1, Lemma 2](https://eccc.weizmann.ac.il/report/2008/080/revision/1/download/#page=2). For a uniform $D$-bit vector $w$ write $`\chi_w(Y)=(-1)^{w\cdot V(Y)}`$. Their Reed–Muller tail gives absolute $`a,b\gt0`$ with

```math
             \Pr_w\{|\mathbb E_Y\chi_w(Y)|\gt e^{-a n/s}\}\le e^{-bD}.
```

This replaces a separate tensor rank estimate and lets $s$ grow. A fixed bounded function $f$ of $Y$ might even depend on earlier frozen data. Put $`\rho=\exp(-a n/(4s))`$ and collect all $w$ with $`|\mathbb E_Y f\chi_w|\ge\rho`$ in a set of relative size $p$. For $`p\gt0`$ orient each such character by a unit scalar to make that expectation nonnegative real. The squared mean-square norm of their average is at least $`\rho^2`$ by Cauchy. A pair in this set has inner product at most $`e^{-a n/s}`$ in absolute value except for a proportion at most $`e^{-bD}/p`$, by fixing the first label and translating the bad set for the second. Hence $`p\le e^{-bD/2}`$ for all large $k$.

Apply this to products of the following functions of modulus at most one.

* A bounded factor from a fixed dictionary of size at most $`2^{2\eta D}`$ independent of $w$.
* Arbitrary unary functions of at most $`2\eta D/n`$ distinct nonconstant affine tests, and an overall scalar in the unit disk.
* When $`s\ge3`$, any binary quadratic sign.

With probability $`1-\exp(-\Omega(D))`$ over $w$, every product has correlation at most $`2\rho`$. Indeed a disk net to accuracy $`\rho/(4+8\eta D/n)`$ suffices for all unary values and the scalar by telescoping. Each test with its two net values uses $`O(n+\log D+n/s)=O(n)`$ bits, with absolute constants. The quadratic costs $`O(n^2)=o(D)`$ in its allowed range. Use a union bound and choose $\eta$ small. This statement applies simultaneously even for products selected *after* seeing $w$.

The remaining issue is why one arbitrary matrix, with many more entries than $D$ and unbounded precision, is controlled by this small collection of products. We work in uniform mean absolute error. None of the following reductions need to preserve the gate cost of actually computing the matrix.

## When many tests disagree

Normalize to a contraction. For determinants, use a singular value decomposition. For each singular value $`\sigma\gt1`$ extend its diagonal block to

```math
              \begin{pmatrix}q&c'\\-c'&q\end{pmatrix},
               \qquad q=1/\sigma,\quad c'=\sqrt{1-q^2}.
```

Apply the original left and right unitaries on the old indices and always select the extra ones. The Schur complement restores the original matrix on any principal set, with common multiplier $`\prod_{\sigma\gt1}\sigma^{-1}`$. For Pfaffians apply the [skew normalization by unitary congruence](when-two-inputs-can-select-a-minor-at-the-real-address.md#two-bounds-for-a-contraction) with the stated square root charge. This uses [Youla's normal form, equation (2)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/964D0AA8DAC0CDB9079F04331B61859D/S0008414X00013584a.pdf/div-class-title-a-normal-form-for-a-matrix-under-the-unitary-congruence-group-div.pdf#page=1).

Write $`e_i`$ for the selection bits and

```math
           W(Y)=\sum_{i,j}|A_{ij}|^2\,{\bf1}_{e_i(Y)\ne e_j(Y)} .
```

The selected value has modulus at most $`e^{-W(Y)/8}`$ in either case. For the determinant the sum of singular deficits $`1-\sigma_j^2`$ on the selected compression bounds the lost squared mass from selected rows to omitted columns. It also bounds loss from selected columns to omitted rows. Add the two inequalities and use $`\log\sigma\le-(1-\sigma^2)/2`$. Take a square root for Pfaffians. Retaining both directions avoids the [one-way loss error](when-two-inputs-can-select-a-minor-at-the-real-address.md#many-entries-crossing-a-partition).

Give the linear part of $`e_i+e_j`$ the weight $`|A_{ij}|^2`$. Retain separate occurrences with different constants. Suppose every space of dimension less than $t$ leaves weight at least $t$ outside. Draw $t$ successive terms proportionally to weight outside the linear span of the parts drawn so far. For uniform $Y$, agreement on the whole sequence has probability $`2^{-t}`$ because the linear parts are independent. On any $Y$ with $`W(Y)\le t/4`$, each next agreement has conditional probability at least $`3/4`$. Thus the small-loss event has probability at most $`(2/3)^t`$. The whole test is negligible in mean absolute value.

In the other case fix a basis of a space of dimension less than $t$ leaving outside weight less than $t$. Partition by its values on $Y$. Within each cell, pairs with linear part in the space either always agree or always disagree. If the latter contribute at least $t$, discard the cell with pointwise error $`e^{-t/8}`$. Else group by equality of selection functions on the cell. The squared Frobenius norm of the cross entries between different groups is at most $`2t`$. This remains true on any smaller cell when identical groups are merged.

### Odd groups in the skew case

Every odd diagonal block of a skew contraction has a zero singular value. If $r$ odd groups are selected, the sum of singular deficits for the selected **full** matrix is at least $`r-2t`$, by adding the squared norms of the diagonal blocks and charging all cross entries. Thus the selected Pfaffian has modulus at most $`\exp((2t-r)/4)`$.

Take the rank of the nonconstant tests for odd groups on the cell. At rank at least $`32t`$, that many independent bits are uniform, so the chance of fewer than $`4t`$ selected odd groups is exponentially small in $t$ by the elementary binomial tail. Discard this cell in mean absolute error. Otherwise refine by their values using fewer than $`32t`$ extra linear conditions. All nonconstant groups now have even size, since they are unions of earlier even groups. Ignore constant-zero indices. Merge constant-one indices. If their count is odd, the answer is identically zero. This leaves only even selected groups.

## Summing the cross entries without a dimension factor

There are at most $`2^{33t}`$ retained cells. Each is specified by $`O(t)`$ affine tests, which we can include in the preceding net since $`tn=o(D)`$. More explicitly enlarge the net's test count by $`100t`$, which costs $`o(D)`$ additional bits. We approximate each retained value by a sum of products on that cell with coefficient mass $`\exp(O(t\log t))`$, with pointwise error at most $`e^{-t}`$.

For a determinant, take independent singular decompositions **within each group**. This costs only a unit phase per selected group since a group is used whole. For Pfaffians first permute to place groups together. Each inversion matters exactly when both its indices are selected, costing one overall binary quadratic sign. Next use unitary congruence within each group, costing a phase per selected group. Thus the diagonal part $B$ consists of scalar entries in the determinant case or skew pairs in the Pfaffian case. The cross part $C$ satisfies $`\|C\|_F^2\le2t`$ and vanishes inside groups. Every scalar or pair in $B$ has magnitude at most one.

Take the selected determinant or Pfaffian of $`B+zC`$ as a polynomial in $z$. On $`|z|=2`$ the modulus is at most $`e^{4t}`$ by the row norm bound for determinants. Indeed row supports of the two parts are disjoint and the logarithm of a row length is at most half its excess squared length over one. Use the square root for Pfaffians. Taylor orders greater than $`10t`$ at $`z=1`$ cost less than $`e^{-t}`$ by Cauchy's estimate and geometric summation.

For a determinant, the coefficient at order $j$ uses a principal minor of $C$ on $j$ indices, times the product of all remaining selected diagonal entries. The selected-set requirement and that latter product are unary factors on the groups. The sum of absolute minor prices is bounded by

```math
          \sum_{|I|=j} |\det C[I,I]|\le \|C\|_F^j .
```

To see this, order the $j$ indices in all ways and divide by $`j!`$. For each permutation term drop distinctness in the sum over index assignments after taking entrywise absolute values. No fixed point contributes. Each cycle of length $`l\ge2`$ gives $`\mathop{\mathrm{tr}}(|C|^l)`$ with $`|C|`$ entrywise, at most $`\|C\|_F^l`$ by Frobenius Cauchy and submultiplicativity. The $`j!`$ cancels. Order zero costs at most one.

For a Pfaffian, the $j$ cross edges use exactly $j$ **whole pairs** of indices, as the leftover entries must match within the prescribed pairs. The shuffle sign from removing whole pairs is one. On those pairs use the Pfaffian expansion. For each matching, contracting the prescribed pairs gives cycles of lengths at least two, including possible double edges. An endpoint entry between two prescribed pairs is bounded by the Frobenius norm of the corresponding two-by-two block of $C$. This symmetric block norm matrix has Frobenius norm $`\|C\|_F`$. Dropping distinctness of pair assignments as before gives cost at most

```math
             \frac{(2j)!}{2^j(j!)^2}\|C\|_F^j\le 2^j\|C\|_F^j .
```

All remaining factors have modulus at most one per group, apart from the permutation phase already charged. Extend the products to all $Y$ using representative affine labels of the groups and cell indicators. This proves the expansion with the claimed cost. In particular there is no loss like the matrix order raised to $t$. The total mean absolute error, including all discarded branches, is $`e^{-\Omega(t)}`$ since every refinement paid its error under the conditional uniform law.

## Return to a single real pair

For each fixed code reserve a private early chain per measured bit avoiding every tapped position and copy as in [the signed calculation](charging-real-thresholds-in-the-bits-of-a-signed-cut.md#return-to-the-two-solutions). Here $s$ denotes the monomial degree, independent of the generator's chain count. Freeze all data except $Y$ and the $`26k`$ by $D$ matrix $U$ on the reserved chains' monomial inputs. They are independent and uniform. The true measured address is $`Z_0(Y)+UV(Y)`$. At a fixed proposed address, the two correction readings no longer depend on $U$, since the reserved answers are set from the other summands. The ordinary difference vector there is independent of both $Y$ and $U$. The root and the first suffix are the only varying address data, and the remaining suffix and markers are zero.

Take an arbitrary orientation for each $Y$, including the sign of $`\Delta_Y`$. Expand by the exact code, proposed address and nonconstant Fourier character $v$ of the address. This expansion keeps the match indicator inside $G$, without conditioning on a returned support. Besides the common normalization every term has the form

```math
         \mathbb E_{Y,U} A(Y)(-1)^{v^\top U V(Y)}G_U(Y),\qquad |A|\le1.
```

The factor $A$ includes the orientation, distinctness test, correction signs and fixed character factors. Cauchy in $Y$ bounds the squared modulus by

```math
          \mathbb E_{U,U'}\mathbb E_Y
                   \chi_{v^\top(U+U')}(Y)G_U(Y)\overline{G_{U'}(Y)} .
```

For independent $U$ and $U'$ the character label is uniform. On the exceptional labels use boundedness of the two responses. For each good label first expand the two sums of minors together, joining each pair of terms by block diagonal sum and conjugating the second. Apply the contraction reduction to each joined term. Its correlation, even with the two description factors, is bounded by

```math
                e^{-\Omega(t)} + 2\rho\exp(O(t\log t)) .
```

The second term uses the simultaneous net. The constants in the first term are absolute. Summing with the original charges costs $`\exp(o(t))`$. Taking square roots and counting all $`2^{O_h(k)}`$ characters, codes and addresses gives (1). Different choices of reserved chains for different codes are harmless since the expansion precedes the freeze. In particular the estimate controls the signed expectation over the actual measurements. One could not replace it by a bound on samples conditioned on favorable supports.

## Cost of recognizing the changing position on these inputs

This family admits direct search. On a canonical layout with the pins and gates in known order, read the pins and evaluate all monomials and measurement chains. With the markers and guard zero these give the actual address. Use the generator circuit to compute the two array readings. Report the first differing coordinate or a default coordinate if none differs. This needs no hidden pin, has a polynomial clock with ordinary parse and size checks and separates every actual pair in this canonical family. The lower estimate applies even in that order. This also shows why the test cannot be extended to arbitrary readers by dropping the cost.

For fixed exterior coefficients, every desired joint response of this coordinate rule is a bounded function of the $`26k`$ measured bits. Its Walsh expansion costs at most $`2^{26k}`$ in absolute sum. A character on those bits is the sign of a binary polynomial of degree at most $s$ on $Y$. Group its monomials by removing the last variable and collecting all last variables for a common prefix into one parity. Each group is a product of at most $s$ binary linear forms. For bits $`b_1,\ldots,b_j`$ use the integer identity

```math
         2^{j-1}\prod_i b_i
         =\sum_{\emptyset\ne I\subseteq[j]}(-1)^{|I|-1}
                                      \bigoplus_{i\in I} b_i .
```

It follows by expanding an XOR as half of one minus the product of its bit signs. Each phase on a group is therefore a diagonal unitary determinant with at most $`2^j-1`$ affine selectors, using one entry $`\exp(\pm\mathrm i\pi/2^{j-1})`$ per summand. Join these by direct sums. For fixed $s$ the number of selectors in each resulting term is $`O_s(n^{s-1})=O_s(D/n)`$ and the normalization adds no charge. Hence the power of $n$ in the joint comparison is sharp. The assertion is about the representation of the functions, without presupposing a fast way to learn it on an arbitrary shuffled print.

For growing $s$ the same construction gives $`O(2^s sD/n)`$ selectors per term. The constant-factor comparison was only for fixed $s$. In the second parameter choice the necessary scale $`D/n`$ is of order $`m/(k^5\log k)`$. The coefficient bound and the count of distinct affine selectors are separate hypotheses. No restriction has been proved for a uniform polynomial procedure with neither restriction.

The random polynomial input above grants the Reed–Muller bias estimate. The earlier [fixed-order Gaussian comparison](when-two-inputs-can-select-a-minor-at-the-real-address.md#what-would-give-the-signed-gap) uses a different rank premise. The new steps here are the joint test on the actual and substituted readings, leakage against linear predicates with arbitrarily repeated labels, and the absolute summation by cycles after the within-group changes of basis. These arguments are written. Priority is open.
