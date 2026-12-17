# How many pins must meet in the genuine signed cut?

December 17, 2026. BIAS, family 947, r1880.

**A constant fraction of all pin pairs must occur together somewhere in the tests of a single matrix.** This is a necessary condition on a representation of the joint response of the reader. It applies on the real inputs, without attaching a proof or a local relaxation to the reader. It allows arbitrary Boolean selection rules per matrix row, arbitrary complex entries, arbitrary matrix order and different orders on every summand. The physical pins supply a constant fraction of the old arity. Counting distinct pairs, the resulting quadratic bound is sharp even when every selection rule reads just two pins.

The other cost is a bound on the sum of absolute normalized coefficients. At polynomial cost both the contact bound and its matching example hold. A polynomial clock alone does not impose such a representation. The example admits direct search.

## One observation about a skew minor

Use a complex skew contraction $A$. Partition its indices into two lists in any fixed order and put the first list before the second. In this grouped order, for all subsets $I$ of the first list and $J$ of the second,

```math
        \mathop{\mathrm{Pf}} A[I\cup J,I\cup J]
              =\langle l(I),r(J)\rangle,\qquad
        \|l(I)\|_2,\|r(J)\|_2\le1 .                                  \qquad (1)
```

Thus the factorization norm $`\gamma_2`$ is at most one. The earlier [split estimate](when-two-inputs-can-select-a-minor-at-the-real-address.md#few-entries-in-squared-norm) used an exponential in the squared cross mass instead. There is no need to discard large cross mass. Returning to the initial order of a Pfaffian still incurs an inversion sign. In particular, (1) applies directly to principal determinants in any order by interleaving their paired indices and keeping each pair together.

For the improvement, first consider *any* skew contraction $P$. Define

```math
   Z=(I-PP^*)^{1/2},\qquad W=(I-P^*P)^{1/2},\qquad
   D(P)=\begin{pmatrix} P& Z\\ -W &P^*\end{pmatrix}.
```

Here $I$ in a matrix expression denotes the identity. We have $`W=Z^\top`$, $`P^*=-\overline P`$, and $`ZP=PW`$. Indeed the two defects are transposes and we can interpolate their positive square roots by one real polynomial on the union of their spectra. Their intertwining passes to every polynomial. Thus $`D(P)`$ is skew and $`D(P)D(P)^*=I`$. [Lean](../lean/CompletingBothSidesOfASkewMinor.lean) verifies the polynomial and block multiplication identities `transfer` and `isometry`. Existence and identification of the positive roots use ordinary finite-dimensional spectral theory.

Replace $A$ by $`D(A)`$, assigning the new indices to either list and **never selecting them**. In the grouped order write the resulting skew unitary as

```math
             \begin{pmatrix}P&C\\-C^\top&Q\end{pmatrix},
                 \qquad C=U\Sigma V^\top
```

with orthonormal columns for $U$ and $V$ and positive singular values in $`\Sigma`$. Use the exterior expansion in the split estimate above. Briefly, the exponential of the cross two-form contributes a product of $`1+\sigma_i U_i\wedge V_i`$. For each set of columns take the top coefficient on each side with its internal two-form exponential and the chosen columns restricted to the selected indices. Split the product of singular values by taking square roots. Assign the sign $`(-1)^{\binom j2}`$ for $j$ chosen columns to one side and conjugate the other side as needed for an inner product.

The squared norm of the left vector is the absolute Pfaffian of the restriction of

```math
             \begin{pmatrix}
              P& U\Sigma U^*\\ -(U\Sigma U^*)^\top&-\overline P
             \end{pmatrix}
```

to the two copies of the selected indices on that side. This follows by the same expansion, pairing each column with its conjugate. On a selected list of length $l$ the sign exponent $`\binom j2+(l-j)/2`$ has constant parity over contributing terms. Unitarity gives $`U\Sigma U^*=(CC^*)^{1/2}=(I-PP^*)^{1/2}`$. The displayed matrix is exactly $`D(P)`$. Its principal compressions are contractions, so their absolute Pfaffians are at most one. On the other side use $`V\Sigma V^*=(I-QQ^*)^{1/2}`$ from the bottom block row, giving the same bound by $`D(Q)`$. This proves (1) for the original selections. The [finite split checks](../experiments/a_principal_minor_on_the_old_measurement.py) check the expansion and conjugation signs. The exterior argument is written.

## Uniform signs in large banks

Take $`c=1`$, $`m=2^k`$ and $`m_0=\lfloor m/k^3\rfloor`$ in the [generator](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source). Set

```math
          n=\lfloor m_0^{1/3}\rfloor,\qquad
          u=\lfloor m_0/(4n)\rfloor,\qquad M=nu .
```

Use $n$ banks of $u$ pins. Their $M$ pin values $Y$ are independent uniform for the comparison. Compute the XOR $X_i$ of each bank, then every pair product $`X_iX_j`$ for $`i\lt j`$, then all $`\binom n3`$ products $`X_iX_jX_l`$ for $`i\lt j\lt l`$ from their corresponding pair and last bit. Complete XOR and AND gates, with one output per operation, fit since $`2M+\binom n2+\binom n3\lt m_0`$ for large $k$. Pin the rest. Pad short clauses to proper width with every signing on the necessary distinct other positions. Each old formula has exactly one solution. Only pin signs vary. Fix the ordering, layout, further physical signing and good private core across the variants. Use every original random measurement on all old positions and the full late law.

Fix a reporting tape, code of the at most $h$ correction positions and truth table, proposed measured address and all generator data except $Y$. As in [the affine comparison](how-many-old-parities-can-select-a-minor-of-the-genuine-cut.md#experiment-and-claim) use

```math
             G(Y)={\bf1}_{\text{reported code matches}}
                          (-1)^{\text{reported mask on proposed change}} .
```

Require **one representation of this whole function on all $Y$**, including failures and fixed replacements for malformed output. This is required at every exterior draw. Coefficients, matrices and functions selecting indices may depend arbitrarily on that draw, including the reserved measurements themselves. A pointwise interpretation would fail immediately. At a single $Y$ the scalar $`G(Y)`$ times the empty minor always works with no contacts, as the supervisor pointed out. Similarly in the earlier description bound, the dictionary is fixed before the reserved measurements, one index covers all $Y$ at a fixed draw and at most the square of the dictionary size is used after differencing.

Allow finite sums of principal Pfaffians of complex skew matrices with scalar multipliers. The odd value is zero and the empty value one. Include principal determinants via the paired construction above. The total price, using all singular values, is

```math
              \sum_i |a_i|\prod_j\max(1,\sigma_j(A_i))^{1/2}
```

in Pfaffian form. Thus a determinant uses the full product instead of its square root. Every index may be selected by any Boolean function on a specified subset of the $M$ pin values. A pair of pins is counted for a matrix if both belong to the specified subset of at least one of its indices. Count each such pair once in the entire matrix. All occurrences of the same pin in the print refer to the same sign variable.

**Claim.** Fix any positive $a,b$ and correction cap $h$. There is an $`\eta=\eta(a,b,h)\gt0`$ such that price at most $`m^a`$ and count at most $`\eta M^2`$ per matrix imply, for sufficiently large $k$,

```math
                      \mathbb E_Y |\Delta_Y|\le m^{-b}.               \qquad (2)
```

Here $`\Delta_Y`$ is the signed difference of the [two scores](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores), averaged on the very same printed clauses and reader tape for each genuine and substituted evaluation, scoring zero on repeated hits. The outer absolute value follows all measurement averages. Taking $b=2$ precludes the [sufficient larger constant](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair), which forces $`|\Delta_Y|\ge 1/m`$ at every old input. In particular at any fixed polynomial price a uniform count $`o(M^2)`$ implies a signed estimate smaller than every fixed inverse polynomial. The price and count are joint. A sufficient separate budget per output bit follows by multiplying the mask signs and code indicators as in the affine comparison. The log prices and the counts add as upper bounds within a product. In that version divide by the $`O_h(k^4)`$ bits used at the fixed address.

## Three lists without joint tests

Take each proposed code separately in a sum, without conditioning on its return. Reserve one of the private chains for each measured bit avoiding all taps and their copies. Let $U$ be the $`26k`$ by $`\binom n3`$ matrix on the cubic old positions in these reserved chains. Freeze the other data and retain the independent uniform pair $`Y,U`$. On the genuine pair the measured address is $`Z_0(Y)+UV(Y)`$, with $V$ the list of all the distinct cubic outputs. On a fixed proposal the two readings at the stated taps are independent of $U$ for fixed $Y$. The ordinary physical difference vector at that proposal is fixed independently of $`Y,U`$. These facts follow exactly as in [the earlier reservation](charging-real-thresholds-in-the-bits-of-a-signed-cut.md#return-to-the-two-solutions). In particular the correction may use early positions, and we retain all aliases.

Orient the signed difference by its sign at each $Y$. Expand by exact code and proposal and take nonconstant address characters $v$. All factors except $`G_U(Y)`$ and $`(-1)^{v^\top UV(Y)}`$ have modulus at most one and depend only on $Y$ and the freeze. They include the orientation, eligibility and proposed correction sign. Use Cauchy in $Y$ before expanding the matrices. As a result each squared correlation is bounded by

```math
      \mathbb E_{U,U'}\mathbb E_Y
         (-1)^{w\cdot V(Y)}G_U(Y)\overline{G_{U'}(Y)},
              \qquad w=v^\top(U+U') .                                  \qquad (3)
```

The second draw is independent. In particular $w$ is uniform, although the two responses can depend on every coefficient in both terms of its definition when we analyze their product.

Put $`r=\lceil K k\rceil`$, with $K$ a sufficiently large constant to be fixed. The following event on $w$ holds except with probability $`2^{-\Omega(r^2)}`$. For **every** three disjoint lists $A,B,C$ of $r$ distinct bank indices each, and every nonzero binary vector $d$ on $A$, the matrix

```math
        H_d(j,l)=\sum_{i\in A} d_i w_{\{i,j,l\}},\qquad j\in B,\ l\in C
```

has binary rank at least $`r/2`$. In fact for fixed lists and $d$ its entries are independent fair bits. For rank at most $`q=\lfloor r/2\rfloor`$ choose $q$ spanning columns, their entries, then the coordinates of every other column. This costs at most $`r+rq+q(r-q)`$ bits versus $`r^2`$. The union costs at most $`3r\log_2 n+r`$ additional bits, absorbed for large $K$.

On the exceptional event bound the actual product in (3) by one. On a good draw expand the two responses and join a pair of summands by block diagonal sum, conjugating the second. Use the [skew normalization](when-two-inputs-can-select-a-minor-at-the-real-address.md#two-bounds-for-a-contraction) to reduce to one contraction. Only constants are added as tests. At most $`2\eta M^2`$ different pin pairs occur in this matrix.

Choose one representative pin per bank **before** sampling $Y$. The representatives may depend on this entire term and its order. By averaging independent uniform choices, there is a choice where at most $`2\eta M^2/u^2=2\eta n^2`$ pairs of representatives occur together. Make an edge on the bank indices for every pair of representatives that does **not** occur together.

For $\eta$ small enough in terms of $K$, there is a complete tripartite subgraph with parts of size $r$. Grant [Shapira and Yuster, September 2026 preprint, Theorem 1](https://arxiv.org/pdf/2609.01498v1#page=2) with their parameter two. At density $`1-\epsilon`$ the part size is at least $`\log n/(12000\epsilon\log 2)`$ for fixed small $\epsilon$ and large $n$. Use $`\epsilon=6\eta`$ since $`\log_2 n\sim k/3`$. It matters that the multiplier on $`\log n`$ can be taken arbitrarily large.

Here is also the elementary special case of their skew bipartite count and matching argument. For any sufficiently small fixed $\lambda$, choose $\eta$ so small that dropping vertices with more than $`\lambda n`$ nonneighbors leaves at least $`0.9n`$ vertices. Divide these into three parts each of size at least $`n/4`$. In the first two parts a uniform $`2r`$-set in the first has at least $`n(1-8\lambda)^{2r}/4`$ common neighbors in expectation, by sampling without replacement. This exceeds $`2r`$ for large $n$ if $\lambda$ is small enough in terms of $K$. Match the two sides of the resulting biclique arbitrarily. A matched pair has at most $`2\lambda n`$ nonneighbors in the third part. At least half of the third part is adjacent to both ends of all but a $`16\lambda`$ fraction of the $`2r`$ pairs, by averaging. A uniform $r$ of the pairs thus have at least $`n(1-32\lambda)^r/8`$ common neighbors there in expectation. This again exceeds $r$. Use the $r$ first endpoints, the $r$ second endpoints and $r$ common neighbors.

Fix the pins other than the representatives in these three groups arbitrarily. The remaining independent bits, denoted by $x,y,z$, are the actual bank XORs on these groups up to fixed flips. Each index test now reads only one group or is constant. There is no bound on the complexity of its dependence within the group. In particular it need not be affine.

## The inversion signs

Group the indices on $x$ first, leaving the other indices in their own relative order. Each inversion is charged only when both indices are selected. It depends on at most two groups. The cubic character restricted to the three groups has trilinear part

```math
              T(x,y,z)=\sum_{i\in A,j\in B,l\in C}
                   w_{\{i,j,l\}} x_i y_j z_l .
```

Every remaining term depends on at most two groups, even if it has degree three. Thus by (1) the desired mean for a normalized term has the form

```math
    \mathbb E_{x,y,z}
       (-1)^{T(x,y,z)} f(x,y)g(x,z)p(y,z)\langle L(x),R(y,z)\rangle,
```

with all functions and vectors bounded by one in modulus or Euclidean norm. This holds for every fixing of the other pins, without losing a factor for their number.

Take the vector mean over $x$ first. Cauchy in $`y,z`$ bounds the squared modulus by its mean squared norm. Expand using two independent values $`x,x'`$. The diagonal costs $`2^{-r}`$. On any off-diagonal pair we can drop the inner product of the two left vectors after taking the absolute value. There remains the correlation of $`(-1)^{y^\top H_{x+x'} z}`$ against a bounded product of a function of $y$ and one of $z$. This is at most $`2^{-r/4}`$. Indeed another Cauchy and averaging over $y$ charges only $`z,z'`$ with equal images under the matrix, of probability $`2^{-\mathop{\mathrm{rank}}H_{x+x'}}`$. We have proved the term bound $`\sqrt{2^{-r}+2^{-r/4}}`$.

This order of the two Cauchy steps is needed. A crossing of two matched index pairs can supply a free sign of the product of their selection predicates, so simply assuming small rank on a two-group grid in the original order would fail.

Multiply the bound by at most $`m^{2a}`$ for the two prices. After restoring the exceptional probability and taking the square root in (3), the sum over all proposals, codes and Fourier terms costs $`m^{O_h(1)}`$. Choose $K$ large enough in terms of $`a,b,h`$, then choose $\eta$ small enough. This proves (2). Nothing in the estimate conditions on what the reader returned or assumes that it can infer the representative indices.

## Testing the opposite direction on this family

The canonical order permits reading the pins, evaluating the complete gates and obtaining the true address, and then reporting a differing physical coordinate. As before use a fixed default if none differs. At fixed exterior this rule's joint response is a function of the $`26k`$ measured bits. Expand it in Walsh characters at total absolute price at most $`2^{26k}=m^{26}`$. Each character is a sign of a binary polynomial of degree at most three in the actual pins. Every term in such a polynomial is constant or the product $`pq`$ of a bit or two-bit monomial $p$ with a bit or a constant $q$.

For $`(-1)^{pq}`$ use a four-index skew matrix with upper entries one on $`13,24`$ and zero elsewhere. Select both ends of $`13`$ by $p$, both ends of $`24`$ by $q$. The crossing gives precisely the desired sign by the four-index Pfaffian formula. All singular values are one. Put all these matrices in direct sum. Each selection reads at most two of the original pins, and at most $`\binom M2`$ distinct pairs are used in total. With determinants instead, three-pin tests and scalar entries $`{-1}`$ suffice. No lower estimate for the number of rows used by an arbitrary program is asserted.

In fact on any shuffled signing of this pinned construction, all old pins can be obtained by resolving their full paddings. Guess the outer guard and a varying array cell in both signs. As in the [direct propagation check](one-changed-sign-at-the-genuine-sat-address.md), also collect shorter clauses from complete paddings. With guard zero the private bits and markers are forced. The measured chains and remaining gates propagate from the pins. Both trials at a differing cell propagate the other cells using the pair clauses. Verify full words on the original clauses and accept a coordinate only from two distinct verified words. The polynomial cap extends to malformed inputs by limiting guesses and propagation to the printed size. The representation upper example uses canonical order, without assuming this recovery preserves the representation under arbitrary shuffle.

Thus a restricted direct exclusion is compatible with perfect separation by an unrestricted reader here. No step derives the hypotheses on selectors or price from polynomial time. The changed ingredient from the extremal graph result was to require three simultaneous lists of logarithmic size with an adjustable constant, instead of freezing enough disjoint triples to leave only individual bits. The signed comparison, unit norm calculation and application to arbitrary per-index predicates are separate from that result. Priority remains open.

## Separate reports and one targeted measurement

The contact bound in individual **mask bits** can also be matched for an inverse-polynomial signed difference on this easy control. For this paragraph the total price after multiplying the used bits is still polynomial. In fact the example has price one per bit. Grant [the target sets and annihilator in the separate probe comparison](how-many-genuine-addresses-can-share-the-old-bit-probes.md#a-matching-construction-at-the-first-useful-probe-order). That result uses probes of stored word bits and many targets. Here we count the pairs of physical pin signs in the representation, and one fixed target suffices. Averaging a character including zero removes a possible full key-rank condition.

The crude count by the whole upper triangle can be sharpened. The two latent vectors have length $`d=2^{\lceil\log_2 k^2\rceil}`$ and differ in at most $`2k`$ positions, by the [walk](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#inputs-and-decisions). Every different product touches such a position, so the number of changing cells is at most $`2kd=O(k^3)`$ on **every** proposal. The code needs $`O_h(k)`$ bits. Thus (2) excludes $`o(M^2/k^3)`$ pin pairs per bit under the stated joint price restriction.

Use a canonical print, and let the target be the all-zero measured address. Call its physical difference $`D_0`$. Use it only if its full indices are distinct and its weight is at least $`kd/4`$. Otherwise take a fair uniform mask. These tests use only the fixed target and the exterior. When used, sample a uniform mask orthogonal to $`D_0`$ and an independent uniform $`26k`$-bit character label $v$ **including zero**. Write $Z$ for the genuine measured address. On the changed cells of $`D_0`$ distribute the bit

```math
                              1+v\cdot Z
```

by XOR as follows. Expand in the actual pins using the constant, linear, quadratic and cubic terms of the old gate computations. Assign every cubic to the pair of its first two pins. Partition these possible pairs as evenly as possible over the changed cells. Each cell adds its assigned terms to its mask bit. Distribute all terms of degree at most two to a single one of the cells. In the four-index construction above the latter terms use only one-pin selectors and constants. Multiplying the signs via direct sum costs one at each cell and the number of tested pairs per cell is $`O(M^2/k^3)`$. Evaluating the expansions, identifying the target change and sampling on a binary hyperplane take polynomial time on the specified layouts. Use ordinary size and syntax checks with a fixed default outside the layout. In particular these selectors are functions of the supplied pins, without any advice about which bank values occur.

For any proposed distinct-hit difference other than $`D_0`$, averaging the orthogonal mask gives mean sign zero. Indeed the proposed difference is nonzero and distinct. For $`D_0`$ the average over $v$ gives $`{-{\bf1}_{Z=0}}`$ regardless of any other candidates having this difference. At fixed pinning $Z$ is uniform over the early measurements and independent of the late lists. Given the late lists let $p$ be the fraction of uniform proposals with distinct hits and difference $`D_0`$. The signed difference for this rule on the target-use event, averaged over the early measurements and coins, is therefore

```math
                              -2^{-26k}(1-p).
```

When the target is skipped, both mean signs are zero because distinct hits ensure a nonzero difference.

The expected factor including target use is bounded below by a positive absolute constant. A fixed proposal has distinct hits with probability $`p_*=(d)_{2k}/d^{2k}`$ bounded away from zero and one. Given these hits at the target the initial latent bits are independent fair bits. Every initial one outside the toggled positions gives $`2k`$ changed edges on its own, so the weight test passes except with exponentially small probability in $d$. For a proposal with a different field root from the target, the hit list is independent of these target tests. This uses the [two-point interpolation and independent initials](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator). Thus even charging just the proposals with different root and repeated hits gives a conditional lower bound $`(1-2^{-2k})(1-p_*)`$ on $`\mathbb E(1-p)`$ given target use.

This gives signed magnitude $`\Omega(m^{-26})`$ for every pinning with the same returned parity used in both experiments. It matches the order of the necessary **contact count** for some inverse-polynomial signal. Its scale is far below the sufficient absolute advantage, and it uses the special old evaluation on these inputs.
