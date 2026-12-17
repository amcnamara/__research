# When every linear label test misses the genuine root

**BIAS, r1875.** The surviving answer to the [one-question test](one-old-answer-after-the-high-coefficients-arrive.md) was an affine function on the group labels. Choose genuine pairs on which **every such function fails**. The price of constant excess increases from order $D$ to order $`kD`$, even with interaction and unlimited local computation on the split input. Here
```math
       c=1,\quad m=2^k,\quad b=2k,\quad N=m^2,\quad
       D=bT/2=\Theta(k^2),\quad \ell=\log_2 M,\quad r=2k .
```
The other parameters are those of the [signed power formula](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source). Use the [old sign split](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#what-is-held-back). The measurements are made on the actual old solution after its signs have been changed. Its measured root $z$ and the $`24k`$ measured suffix bits together are uniform before any conditioning.

Write $`H_i(z)=a_i+A_i X(z)`$ for the high labels of the visits in the generating coordinates. Put
```math
                  S(z)=\sum_{i=1}^r H_i(z)\in\mathbb F_2^\ell .
```
Use the original distribution on the two genuine words restricted to $`S(z)=0`$. This is the same as restricting first and then requiring distinct hits $E$, the original promises and the public tests. The event $`S(z)=0`$ alone costs exactly a factor $M$ before those tests. Both parties may be told that it holds. No value of $z$ is provided. The condition need not be recognized publicly. The algebraic order of the labels and of the roots can be hidden.

* For any fixed positive excess, any fixed correction allowance $h$ and any fixed total number $q$ of answer bits from the old side, the late side needs $`\Omega(kD)`$ bits sent **to** the old side. Even on the restricted distribution and even granting the old solution on the answering side, the mean success is at most $`1/2+o(1)`$ if that communication is $`o(kD)`$.
* With access to the old solution on its own side, there is a matching protocol with one old answer and $`O(kD)`$ bits sent from the late side. It uses a quadratic function on labels as an ordinary physical parity. Its mean success on this distribution tends to $`3/4`$. The substituted success tends to $`1/2`$, even for a fresh root restricted by the same zero sum. It requires no auxiliary labels from the generator on the received signed formula. The acquisition of the one old answer is a separate cost.

The claims concern the information reaching the choice of the final cut. A general joint computation can exceed this budget. In particular an algorithm that solves for the old root can simply send the $b$ bits of that root and need no communication in the opposite direction. The obstruction below needs the bound on $q$.

## Reduction on the zero sum

Write $`I=(I_1,\ldots,I_r)`$ for independent uniform labels, and use the normalized root functional
```math
             [v]=M\mathbb E_z {\bf1}_{S(z)=0} v(z).
```
For the labels $I$ given zero sum, any $`r-1`$ visits are independent uniform. On a fixed root the same conditional law holds over the high draw.

First fix the interactive coins. The bit budgets must include the choice to stop, if it carries information. With the usual public protocol tree, pad by dummy transmissions. At most $`2^{s+q}`$ full transcripts are possible for $s$ bits sent from the late side. The set of old inputs consistent with their answers to a **fixed** transcript is independent of the late draw. Once this draw is fixed, there are at most $`2^q`$ realized old parts. The final cut is fixed on each part. Use $w$ for the probability of one specified set given $z$, averaging the old input including the suffix as in the [one-answer reduction](one-old-answer-after-the-high-coefficients-arrive.md#from-the-physical-reader-to-products-of-one-label-function). In particular $`0\le w\le1`$.

Here are the changes needed in that reduction. Charge absolute errors before choosing the part, and average over the high draw if necessary.

1. At fixed root and over the random suffixes the independent low and initial polynomial comparison still holds. Its union bound now includes $`2^{s+q}`$ choices with $`s=O(k^3)`$. The error $`k^6 2^{-12k}`$ and failure $`\exp(-\Omega(k^4\log k))`$ there can both be multiplied by $M$. A correction affects the sign only at a hit on at most $`2h`$ sites. The expected count of visits to any specified group under the zero sum is $`r/M`$. On the actual high table the normalized counts are simultaneously within $`o(1)`$ of this by the high comparison below. This charges $`O_h(1/k)`$ for the correction even after selection.
2. The convex combination over diagonal masks still applies. Fresh low signs in group $i$ have mean $`f(i)\in[-1,1]`$. Replacing sampling without replacement by these means after weighting by distinctness has expected error $`O(1/k)`$ for the optimum on this restricted distribution. Here is a direct justification of the uniformity. In the notation of [the coupling](one-old-answer-after-the-high-coefficients-arrive.md#keeping-the-distinctness-weight), the error is at most
```math
                    \frac{Z}{L}\sum_i j_i(j_i-1)d_i ,
       \qquad Z=\prod_{i:j_i=1}|f(i)|,\qquad d_i=1-|f(i)|.
```
Use instead the singleton product on the **first** $`r-1`$ iid visits. Adding one last visit may remove a singleton. Replace each factor by $`1-d_i/2\ge1/2`$ first. This bounds $Z$ by twice that modified product on the first visits. Its mean is $`O(\exp(-c_1\sum_i d_i))`$ for an absolute $`c_1\gt0`$ by the [singleton estimate](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#a-bounded-test-for-a-sparse-part), with one fewer visit. Each group count has bounded fourth moment, by independence through four visits. Apply Cauchy as in the coupling. The displayed error, with these upper factors, is polynomially bounded and there are $`(L+1)^M`$ possible profiles, so the high comparison applies directly.
3. Replace the distinctness weight by the constant $`p_*`$, the distinctness probability under independent labels and lows. The mean absolute cost is $`O(1/\sqrt{k})`$. The comparison of the falling factorials to $`\exp(-C_2/L)`$ uses only third moments. For $`C_2=\sum_i\binom{j_i}2`$, the mean $`\mu=\binom r2/M`$ and variance at most $`\mu`$ use at most four visits. The exponential on the nonnegative axis with negative argument is Lipschitz with constant one. In particular the joint probability charged to $`E,S(z)=0`$ before the checks is $`(p_*+O(1/\sqrt{k}))/M`$. Losses of the original checks on $E$ are still negligible after multiplying by $M$.

The **high comparison** used here is for any preselected list of $`2^{O(k\log k)}`$ polynomially bounded functions of the label tuple, with the polynomial in $k$. On the random high print their normalized root means differ from their iid means conditioned on zero sum by at most $`2^{-k/2}`$ except with probability $`2^{-\Omega(k^2)}`$. Apply the [even moment bound](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md) at order $`T=\Theta(k)`$ to the functions multiplied by $M$ times the zero-sum indicator. Values of the tuple on this many distinct roots are independent by the [odd-power independence](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator). The resulting moment root is at most a polynomial in $k$ times $`2^{-k}`$. This argument has **no union over the transcripts**. In particular $`[1]=1+o(1)`$.

Consequently it suffices to bound from below, uniformly on the transcript library and all mask profiles,
```math
                           \left[w\prod_{i=1}^r f(H_i)\right].          \qquad (1)
```
Except on a set of negligible probability we will show (1) is at least $`-o(1)`$ if $`s=o(kD)`$. This suffices after summing over at most $`2^q`$ parts, averaging the fixed coin comparisons and dividing by the real surviving mass. The exceptional cost after restriction is at most $M$ times the original exceptional probability.

## A rank budget for any transcript

Use the normalized Walsh expansion on the label alphabet and put $`\epsilon=2^{-\lfloor k/10\rfloor}`$. For one old weight $w$ and $`1\le j\le r-1`$, keep the last $`r-j`$ labels in a factor $V$. Include the product of $f$ on those labels, the constant one, or one character of the tail, with either sign. Also allow multiplication by any character of the tail. All these factors are bounded by one. Condition on the matrices and offsets of the tail. Consider all patterns $`\nu\in(\mathbb F_2^\ell)^j`$ for which, with at least one such $V$,
```math
        \left|\mathbb E_z w(z)V(z)
            (-1)^{\sum_{i\le j}\nu_i\cdot H_i(z)}\right|
                      \ge\epsilon .                                \qquad (2)
```
Except with negligible probability, their span has dimension at most
```math
                  d_0=\lceil3s/D\rceil+\lceil\sqrt{k}\rceil=o(k)
```
simultaneously for all $w$ and $j$. Indeed for any $a$ independent patterns the associated power coefficients are independent uniform $D$-bit vectors. For each choice of the tail factors apply the [list energy bound](one-old-answer-after-the-high-coefficients-arrive.md#two-facts-about-the-power-signs) with the corresponding weights. Including the choices of the patterns and of the factors costs at most $`2^{O(ak\log k)}`$. After integrating the bound and including all transcripts and all $j$ the failure cost for $`a=d_0+1`$ is at most
```math
              2^{s+q+O(ak\log k)}
                 \left(\frac{4}{3\epsilon^2 2^D}\right)^a .
```
Giving each pattern its own tail factor in this count is important. The old weight is fixed for each such family.

Enlarge the span by all patterns with the same entry at all $j$ visits. Call the resulting space $`\Lambda`$, of dimension at most $`d_0+\ell`$. For any admissible tail product and any pattern outside $`\Lambda`$, its correlation with $`wV`$ under the bracket is at most $`M\epsilon`$ in magnitude. Expand $`M{\bf1}_{S=0}`$ as the sum of the $M$ characters of $S$. Each adds one repeated pattern and a tail character. A large term would put the original pattern in $`\Lambda`$.

## Why concentration still works below the rank budget

A naive expansion over all visit patterns can have absolute coefficient sum as large as $`M^{r/2}`$. We adapt the number of visits expanded to the information in the **squared** coefficients. All comparisons for truncating the expansion will be independent of the library.

Write
```math
               \rho=\max_\lambda|\widehat f(\lambda)|,\quad
               F=M(1-\rho),\quad A=\sum_\lambda\widehat f(\lambda)^2\le1 .
```
If $`A\le1/2`$, the squared product on the first $`r-1`$ visits has conditional iid mean $`A^{r-1}`$, so the high comparison and Cauchy suffice. Otherwise let $`p_\lambda=\widehat f(\lambda)^2/A`$ and let $H$ be its binary entropy. Every positive probability is at least $`(ML)^{-2}`$ by integrality of the mask counts. Put $`a=k/100`$, and take the largest $`j\le r-1`$ with $`jH\le a`$. This allows at least one visit for large $k$.

For $`G(I)=\prod_{i\le j} f(I_i)`$, retain the modes whose probability under the product law of $p$ lies between $`2^{-jH-a/4}`$ and $`2^{-jH+a/4}`$. Denote the truncation by $U$. The omitted squared coefficient mass is at most $`\exp(-\Omega(k/\log^2 k))`$. Indeed the information per coordinate is bounded by $`2\log_2(ML)`$, so use the bounded-sum tail estimate on its $j$ independent copies and multiply by $`A^j\le1`$. There are at most $`2^{5a/4}`$ retained coefficients with absolute sum at most $`2^{5a/8}`$ by Cauchy.

The first $j$ labels remain independent uniforms in the conditional iid calculation. Thus the same squared error bound holds there. On the roots,
```math
                        [(G-U)^2]=o(1).
```
For the $`G^2`$ term apply the high comparison. For the cross term include all individual products of $G$ with a character of the first $j$ visits. For the last term include all individual characters. These lists still have size $`2^{O(k\log k)}`$. The discrepancy after recombination is at most $`2^{-k/2}(1+2^{5a/8})^2`$. This argument applies also to the square of **any** further selection of terms of $U$, even after seeing the print, because only the absolute coefficient cost enters.

Consequently we can use $U$ in (1) with error $`o(1)`$. Outside $`\Lambda`$ the contribution is at most $`M\epsilon 2^{5a/8}=o(1)`$ by (2) and the zero-sum expansion. Inside $`\Lambda`$ use Cauchy and the preceding square estimate. We need the retained squared coefficient mass in this subspace.

* If $`j\lt r-1`$, then $`jH\gt a-\ell`$. Every retained squared coefficient is at most $`2^{-3a/4+\ell}`$. At most $`2^{d_0+\ell}`$ of them can be in the space. Their total is negligible.
* If $`j=r-1`$, pick at most $`d_0+\ell`$ **visits** whose coordinates identify every element of $`\Lambda`$, by taking the visits containing pivots. On those visits summing products of squared coefficients costs at most one. Bound the other coefficients individually by $`\rho^2`$. This gives
```math
              \sum_{\nu\in\Lambda} \widehat G(\nu)^2
                 \le \rho^{2(j-d_0-\ell)}
                 \le \exp(-2(j-d_0-\ell)F/M).
```
[IndependentVisits.occupied](../lean/IndependentVisitsOnThePowerAddress.lean) checks the product bound with arbitrary distinguishing coordinates. Here it suffices to apply it to rational Walsh coefficients.

Thus for
```math
        F\gt\min\big\{\log_2 k,\sqrt{k/(d_0+\ell)}\big\}
```
even the absolute value of (1) tends to zero. In the remaining case the following one-sided use of the zero sum is necessary.

### Products close to a character

Take $`j=r-1`$ in (2), irrespective of the entropy calculation. For a maximizing $`\lambda`$ write $`f(i)=\sigma(-1)^{\lambda\cdot i}(1-e(i))`$, where $`\sigma\in\{-1,1\}`$, $`0\le e\le2`$ and $`\sum_i e(i)=F`$. On the zero sum the product of the leading signs is **positive**, since $r$ is even. Drop the factors $`1-e`$ at the pivot visits identifying $`\Lambda`$ and at the last visit. The bracket error is at most
```math
                    (d_0+\ell+1)(F/M+2^{-k/2})=o(1).
```
This follows by telescoping, the high comparison for each individual $e$ and the bound on $F$.

Expand the remaining factors by elementary symmetric functions of the $e$ values through order $`p-1`$, where $`p=\lceil8\log_2 k\rceil`$. The Taylor remainder in absolute value is bounded by the elementary symmetric function of order $p$, as in the [one-answer truncation](one-old-answer-after-the-high-coefficients-arrive.md#the-other-profiles). Its iid mean given zero sum is at most
```math
                 \binom rp (F/M)^p \le (\exp(1)rF/(pM))^p=o(1).
```
For the empirical comparison expand the remainder bound itself. The Fourier absolute sum is at most $`\binom rp F^p=2^{o(k)}`$, so the high comparison on individual characters suffices, even for the selected pivot set. The truncation itself also has absolute coefficient sum $`2^{o(k)}`$. None of its nonzero patterns can be in $`\Lambda`$, since they are zero on the pivot visits. Their combined contribution is bounded in magnitude by $`2^{o(k)}M\epsilon=o(1)`$. The constant coefficient is at least $`-o(1)`$, since the original product on the remaining visits has nonnegative iid mean and the iid remainder is $`o(1)`$. Finally $`w\ge0`$. This proves the lower bound on (1).

To phrase the quantifiers, if a fixed advantage had protocols on a subsequence with $`s/(kD)\to0`$, the proof would apply on that subsequence. This gives the claimed lower bound for fixed $q$. It allows arbitrary adaptive support choices on the receiving side, so the result does not follow by charging just a single preassigned character.

## What the anonymous print gives for the converse

A product of two label bits at one visit is quadratic in the power coordinates. Its sum over visits could be sent using $`O(D^2)`$ bits as an arbitrary quadratic. We need $`O(rD)`$. The rank factorization suggested by the generation is hidden. There are no separate high wires to read, and a quadratic lifted arbitrarily from a table on the power locus can have large rank. We recover the actual high visits, up to common permutation and changes of charts. This will let the late side use just the two needed coordinates of each visit.

Use iid old measurements for this direction. The [signed recovery](one-old-answer-after-the-high-coefficients-arrive.md#finding-short-questions-on-the-physical-input) gives, on the ordered roots,

* their $b$ independent affine bits in a common physical order, using the echelon basis of the old measurement space,
* the binary function space $`\mathcal W`$ spanned by the constant and power coordinates, with its normalized basis fixed before the late draw,
* the group changes $`J_z=\sum_i e_{H_i(z)}`$, with sums in the binary field, and
* binary coordinates on the groups, up to a fixed invertible affine transformation.

Here the first basis depends on the row space of the **root** measurements alone. Only their old-name linear parts enter it. Erasing the old signs and using representatives to compute this basis yields a common ordering even if the table of representatives is obtained with the late gates. The last assertion holds except with probability $`2^{-\Omega(k^2)}`$ for the high intersection, in addition to the costs of the original checks. For the last assertion and all further steps, success before restriction with negligible failure suffices since the new conditioning costs only $M$ and a constant factor. A translation on the groups preserves the zero-sum condition because $r$ is even.

### Finding the field chart

Let $K$ be the field of size $N$ and write $`T=2^w`$ in this subsection, so $w$ now denotes a window length. Over $K$, the functions in $`\mathcal W`$ after extension of scalars have basis the constant and the powers $`z^e`$ whose nonempty binary support lies in $w$ consecutive positions on the cycle of length $b$. This is the [cyclic exponents calculation](a-prescribed-public-advantage-without-a-known-word-or-address.md#what-the-signed-reader-can-derive).

Intersect the binary space with Boolean degree at most two on the $b$ physical root bits, then take the homogeneous part of degree two. The resulting wedge space over $K$ is
```math
           \left\langle d_i\wedge d_j:
                 0\lt\mathrm{dist}_{\rm cyc}(i,j)\lt w\right\rangle ,
                \qquad d_i=(z\mapsto z^{2^i})_{\rm linear}.
```
Indeed the $`d_i`$ are an independent basis over $K$, since a linearized polynomial of degree less than $N$ vanishing on the field is identically zero. In the associated graded space of Boolean functions, the squares of linear forms are zero. Products indexed by distinct subsets of this basis are independent at each fixed degree, by the exterior power of the basis change. Thus terms of greater weight cannot cancel to give a quadratic. The extraction uses binary table operations. Passing to $K$ commutes with these linear intersections and images.

Solve for all binary endomorphisms $U$ of the space of linear forms such that
```math
                   v\wedge v'\longmapsto
                       Uv\wedge v' + v\wedge Uv'
```
preserves the extracted space. This is the [graph preserver calculation](one-saturation-for-hidden-classes-of-binary-clauses.md#a-shear-can-preserve-the-graph-while-losing-a-literal) related to [Dani and Mainkar, Transactions of the AMS 2005, Proposition 4.1](https://people.se.cmich.edu/maink1m/trans.pdf#page=6). We only need a coefficient calculation in characteristic two. For distinct $`i,j`$, there is a neighbor $a$ of $i$ different from $j$ and not a neighbor of $j$. To see this, orient a shorter arc from $i$ to $j$ and take $a$ at distance $`w-1`$ from $i$ in the reverse direction, using $`b\gt4w`$. The coefficient on $`d_j\wedge d_a`$ in the image of $`d_i\wedge d_a`$ forces the $`(j,i)`$ entry to vanish. Conversely every diagonal works. The solution space over $K$ therefore consists of all diagonals in this basis.

Frobenius on the coefficients cycles this basis. The binary solutions are exactly the diagonals $`(\beta,\beta^2,\ldots,\beta^{2^{b-1}})`$ for $`\beta\in K`$. These form a binary space of dimension $b$. Enumerate its $N$ elements and the field elements to find a simple spectrum. A generator of the field over the prime field gives one. Take one eigenform and evaluate it on the physical root coordinates. Up to identifying fields, the resulting chart is
```math
                     u=\alpha z^{2^a}+\eta,\qquad \alpha\ne0 .
```
It has the same allowed power support. Equivalently, translation expands a supported power into terms indexed by subsets of its support, scaling keeps the support, and Frobenius rotates it. Both directions of change preserve the space. No generator origin or scale is needed.

### Products on separated windows

Write the recovered group coordinates using indices $`p=1,\ldots,\ell`$. The unknown high bits have the form
```math
                   h_{i,p}(u)=c_{i,p}+\sum_e C^p_{e,i}u^e
```
on the allowed nonempty exponents. The $i$ index runs over visits. Columns $`C^p`$ are over $K$. Given any subset of group bits, sum the corresponding product on the groups where the entry of $`J_z`$ is one. This gives the binary sum over all visits of the same product of the $h$ values, **including when a group is visited repeatedly**. Interpolate its unique reduced polynomial in $u$ of degree less than $N$. Use this for all pairs and triples of distinct group bits.

Choose three disjoint arcs of length $`\lfloor b/8\rfloor`$ with gaps at least $`\lfloor b/8\rfloor`$ on the cycle. On each arc take as an anchor the list of allowed exponents supported entirely there. Each anchor has $`\Omega(D)`$ entries, by counting starts with the full $w$ positions available. For a pair or triple of exponents on distinct anchors the coefficient at the **sum** comes only from those exponents in some order. This also holds for a pair consisting of any one allowed exponent and a sufficiently distant anchor exponent. For every allowed exponent at least one whole anchor is that distant, for all large $k$.

Here are details for carries. Use ordinary addition on the cyclic binary positions, reducing a positive exponent modulo $`N-1`$ to the range from one to $`N-1`$. For at most three nonconstant factors the incoming carry is at most two. Two consecutive empty positions absorb every carry. One may cut in a long empty gap and use ordinary addition, since each input uses at most $w$ positions in a single interval. Merge their containing intervals through gaps of fewer than two positions. A merged interval and its possible outgoing carries occupy at most $`3w+6`$ positions. Require the target supports to be separated by more than this, which holds in the applications for large $k$. Each merged interval can then meet at most one target support. To produce as many target supports as factors, every factor must be nonconstant and each interval must stand alone. No carry occurs, and the resulting exponents are exactly the prescribed ones. This proves the assertion, including possible reductions of powers.

On each anchor $a$, the matrix obtained by juxtaposing all $`C^p_a`$ has full column rank $`r\ell`$ over $K$ except with negligible probability. For a fixed choice of the two affine charts, all the column inputs are independent uniform binary vectors of dimension $D$ before computing their restricted coefficients. The map to a whole coefficient column extends to an invertible linear map over $K$, by the power basis. After restriction to $`n_a`$ rows it has rank $`n_a`$. Membership in any fixed $t$-dimensional subspace of that output therefore has binary probability at most $`2^{-(n_a-t)}`$. One can keep $`n_a-t`$ independent equations over $K$ and expose the other binary entries first. Apply this sequentially to the columns. The cost remains negligible under a union over $`2^{O(\ell^2)}`$ group charts and at most $`bN^2`$ root charts. Here $`r\ell=O(k\log k)=o(D)`$. In particular this property is available after adaptive selection of the coordinates.

### The visit index from the quadratic and cubic coefficients

For distinct anchors $`a,b`$ and distinct axes $`p,q`$ the observed pair block of separated coefficients is
```math
                      C_a^p(C_b^q)^{\mathsf T}
                        +C_a^q(C_b^p)^{\mathsf T}.
```
Here $b$ as an anchor index is local to the block calculation. Its column space on $a$ is the sum of the two corresponding column spaces. Thus for any $p$ on $a$ we can project by an $r$-row map $`L_{a,p}`$ killing all other axes and giving
```math
                         R_{a,p}=L_{a,p} C_a^p
```
invertible. Take the left null space against the sum of pair blocks omitting $p$, then choose $r$ independent image rows against a pair containing $p$. There are at least three axes. In particular we know
```math
                  Q_{a,p;b,q}= R_{a,p} R_{b,q}^{\mathsf T}
```
for distinct anchors and distinct axes by projecting the pair blocks on both sides.

Take three distinct anchors with three distinct assigned axes. The cubic coefficient at the sum of their exponents is the sum of six assignments of the axes to the anchors, each summed over the visits with the **same** visit index in all factors. Applying the three maps $L$ leaves just the prescribed assignment. Write the corresponding three matrices $R$ as $`U,V,W`$. The projected tensor thus has slices
```math
                  T_j=V\,\mathrm{diag}(U_{j,1},\ldots,U_{j,r})W^{\mathsf T}.
```
This is where we use the simultaneous decomposition idea of [Leurgans, Ross and Abel, 1993](https://doi.org/10.1137/0614071) and the Jennrich step in [Bhargava, Schulman and Sivan, ICALP 2026, Lemma 9](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.31/LIPIcs.ICALP.2026.31.html). The latter uses real factors. We have a binary extension field, the contracted tensor only after removing the other five assignments, and a known pair product. Here is the complete step in this setting.

Right multiply each slice by the known $`(VW^{\mathsf T})^{-1}`$. The common eigenspaces are the column lines of $V$, since the ordered eigenvalue tuples are the distinct columns of $U$. Compute them by successively splitting spaces into eigenspaces of the next slice, trying the $N$ field elements. The eigenvalues on each final line give the full column of $U$, including its scale. This recovers $U$ up to a permutation of visits. Now use each available $Q$ with one end known to recover the other matrix with this same permutation. The graph joining different-anchor, different-axis pairs is connected. For two vertices that do not have such an edge, use an anchor and an axis outside those of both to give a common neighbor.

For any allowed exponent $e$ and axis $p$, pair it against a distant anchor $a$ with another axis $q$. The row of coefficients against this whole anchor, multiplied by $`L_{a,q}^{\mathsf T}`$, is $`C^p_{e,:} R_{a,q}^{\mathsf T}`$. Thus we recover all nonconstant coefficients. Subtract the sums of products with the recovered constant-free functions from the pair products. The remaining nonconstant vector is
```math
                           C^p c_q+C^q c_p,
                 \qquad c_p=(c_{i,p})_{i=1}^r .
```
The same projection and inversion recover the constants. Every visit can now be evaluated on the whole root table. Check the affine representations over the binary power basis and agreement with every observed group column. A missing rank, dimension, diagonalization or table check causes fair fallback. Polynomial caps on the stated dimensions suffice on arbitrary inputs. This does not recover the low offsets or the old solution.

### Sending the question

Choose two independent label directions in the computed coordinates. For instance sample two uniform affine binary functions and use fair fallback if the linear parts are dependent. This failure costs $`O(1/M)`$. Write the corresponding recovered bits at visit $i$ as $`U_i,V_i`$. Send their $`2r(D+1)`$ coefficients in the common early power basis including constants. The required answer is
```math
                          \sum_{i=1}^r U_i(z)V_i(z)\pmod 2 .
```
This is exactly the change of the ordinary parity on diagonal groups where both chosen functions are one. Include that parity if the return says one and otherwise use a fresh uniform parity. Once the calculation with the early table is available, this consumes a polynomial number of operations and bits. The answer can be computed given the old solution. Without that assumption its computation is a genuine requirement on the old side.

For the iid high law given zero sum, the two strings are independent uniforms on the even subspace of length $r$ because the directions are independent and $r$ is even. The signed mean of their inner product is $`2^{2-r}`$, since the annihilator consists of the zero and all-one strings. The conditional probability of a positive answer bit is therefore $`(1-2^{2-r})/2`$. Without the zero-sum restriction the signed mean is $`2^{-r}`$. Both comparisons apply on the actual root table up to $`o(1)`$, uniformly over all choices of two affine functions by the high comparison and its unconditional version. The discarded rank, promise and reconstruction events have negligible cost. Distinctness changes the estimates by $`O(1/\sqrt{k})`$ by the absolute weight comparison. Hence the trial succeeds with probability $`3/4+o(1)`$.

On a fresh uniform root and suffix on the **same** print, the chosen mask's mean paid sign is $`o(1)`$, with or without imposing the zero sum on this second root. For the restriction divide by $`[1]`$ on the high comparison event. This estimate is simultaneous, so the choice between mask and fallback on the true answer does not change the conclusion. The uniform parity has zero mean sign on every nonzero difference. Under the zero-sum law on the true root, before imposing distinctness on the two respective trials, the substituted minus genuine paid sign is $`p_*/2+o(1)`$. The true side remains a genuine calculation. These numbers use the hypothetical answer, and cannot be inserted into the [search implication](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) without acquiring it.

## Two separate checks

The [signed test](../experiments/asking_one_bit_when_all_linear_group_parities_fail.py) uses the 32 old polarity settings of the [previous replay](one-old-answer-after-the-high-coefficients-arrive.md#physical-check-with-no-supplied-word). The input to the reader has 1,236,892 names and 5,118,749 signed clauses. It recovers the old equations and the eight columns without the generating labels. Only the scoring code uses those labels to identify the two roots at which all seven nonzero linear label directions fail. There are eight genuine settings at these roots.

Here an unordered pair of physical loop sites is a line in the three-bit label space for **any** hidden labeling. It is the intersection of two independent affine planes. We therefore test all 28 such quadratic masks directly. The first attempt sent only seven bits per question, which requires even table weight. **Sixteen** of these quadratic responses have odd weight. We send all eight table bits at this size. One return is computed from the old odd literal equations, valid for these inputs and not guaranteed by uniqueness alone.

| Selection | Genuine | Fresh uniform root | Fresh root restricted to the two |
|---|---:|---:|---:|
| Uniform pair, four settings | $`11/14`$ | $`31/56`$ | $`9/14`$ |
| Uniform pair, other four | $`11/14`$ | $`4/7`$ | $`9/14`$ |
| Five fair bits and fallback, first four | $`3/4`$ | $`35/64`$ | $`5/8`$ |
| Five fair bits and fallback, other four | $`3/4`$ | $`9/16`$ | $`5/8`$ |

All 32 settings passed distinctness. The capped draw uses one of 28 pairs on the first 28 codes and a fair parity otherwise. The second experiment is needed because this tiny power table does not have the asymptotic separation of windows.

The [visit test](../experiments/recovering_the_visits_in_a_quadratic_group_question.py) starts at the algebraic input of the converse. It uses 24 scrambled binary root bits with the two odd powers one and three, two visits and eight groups. First the binary quadratic space alone gives a 24-dimensional preserver. Its second tried element yields the field representation. The second input is the anonymous group table as reduced univariate polynomials in that chart. There are no visit columns attached. The test checks all exponent sums of up to three factors for the three seven-entry anchors in use, including reductions and repeated arguments. Among 48 exponents, six have one allowed reference anchor, 39 have two and three have all three. The two eigenvalues used to split the visits were 2007692 and 13482384. All 294 field entries, counting constants, agreed with the original functions up to the recovered affine change and visit order. The script checks the resulting anonymous group polynomials as well. This is a separate finite algebra test. Its parameter choices do not satisfy the large distinct-column promise of the physical generator.

```sh
python3.13 -B experiments/asking_one_bit_when_all_linear_group_parities_fail.py
python3.13 -B experiments/recovering_the_visits_in_a_quadratic_group_question.py
D=$(pwd)
cd ../math
~/.elan/bin/lake env lean --trust=0 -DwarningAsError=true "$D/lean/IndependentVisitsOnThePowerAddress.lean"
```

Both tests and the Lean 4.19 check passed from a clean archive of `53e89951f`. The Lean result used trust zero with `propext`, `Classical.choice` and `Quot.sound`. The high-rank argument, the reconstruction theorem and the communication bounds are mathematical arguments. The split deliberately permits the old side to know the solution for the lower bound. Neither that grant nor the verified odd-equation test supplies a general reader for the old source.
