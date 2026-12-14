# How much Schmidt mass must a cubic sampler discard?

[Coherent continuation](what-crosses-a-cut-before-the-cubic-tape-is-read.md) preserves this tail coefficient when the joint information of the two crossing transcripts and later permission action and the selected quantum cost are sublinear.

A pure tape measured before the guards run cannot spread an inverse-polynomial fraction of its mass across exponentially many cubic labels with linear conditional entropy if both its Schmidt ranks and its number of crossing permission patterns are polynomial. This holds at **every polynomial tape length**. More generally the sum of the squared Schmidt tails, divided by the physical success probability, must pay at least two units per bit of entropy to leading order. The factor two is sharp.

## Measured controls and the bound

Fix positive integers $`b,m,R`$. Measure a normalized pure state on $m$ qubits in the computational basis to get $Z$. Compute the flags from right to left. In binary coordinates use

```math
 X_i=Z_i\left(d_i+\sum_{h\gt i}G_{ih}X_h\right),
 \qquad Y=c+\sum_{i=1}^m h_i X_i,\qquad
 S_b=\{(x,x^3):x\in\mathbb F_{2^b}\}.
```

The decoder columns $`h_i`$ and offset $c$ have $`2b`$ bits. A filter may use the whole tape. It retains only outputs in $`S_b`$ and succeeds with probability $`p\gt0`$ under the original measurement. Write $`H(Y)`$ for entropy in bits **under the retained law**. At cut $j$ the coefficient block $`G_{\le j,\gt j}`$ has binary rank at most $k$. Use the same order for the tape and flags. The proof uses only that at most $`2^k`$ distinct crossing vectors occur at each cut when ranging over **all** suffix tapes. That count can also be used directly.

Reshape the original amplitudes into a matrix $`M_j`$ with rows indexed by the first $j$ measured controls and columns by the rest. Write $`\tau_j`$ for the sum of the squared singular values beyond the largest $R$, counting a missing tail as zero. The cuts use separate truncations of the original state. No single compressed tape is assumed. Put

```math
 \Delta=\sum_{j=1}^{m-1}\tau_j,\qquad
 E=\left(\sqrt{(m-1)\epsilon}+\sqrt{\Delta}\right)^2.
```

For every $`0\lt\epsilon\lt1`$,

```math
 H(Y)\le
 \log_2\left(\frac{m(m+1)}{2}\,\frac{24\cdot 2^{2k}R^2}{\epsilon^3}\right)
 +\frac12+\frac{E}{2p}. \qquad (1)
```

In particular, suppose $`m,R,1/p`$ are polynomially bounded in $b$ and $`k=O(\log b)`$. Set $`\epsilon=p/(m(b+1)^2)`$. The logarithm costs $`O(\log b)`$ bits. On any subsequence of bounded $`\Delta/(bp)`$ the contribution from the base error and cross term in $`E/(bp)`$ tends to zero. Thus

```math
 \liminf_{b\to\infty}\frac{H(Y)}{b}\ge\alpha
 \quad\Longrightarrow\quad
 \liminf_{b\to\infty}\frac{\Delta}{bp}\ge2\alpha. \qquad (2)
```

Exact rank at most $R$ leaves only logarithmic entropy. Even $`\Delta=o(bp)`$ forces total variation from the uniform graph law to tend to one. Indeed, in a coupling agreeing with probability one minus the variation distance, the uniform label costs at most one bit for the agreement indicator and $b$ extra bits on disagreement once $Y$ is known.

The [success sweep](resampling-only-successful-tapes-on-the-cubic-graph.md) and [charge for dependence](paying-only-for-dependence-on-enabled-guard-decisions.md) allow arbitrary crossing permissions. Here the crossing ranks are bounded, but a large dependence cost is allowed. The [support comparison](sidon-interfaces.md#si-diff-bounded-differential-multiplicity-and-imperfect-output-sets) counts distinct exceptional outputs. In this test they can occupy nearly all the probability and have arbitrary support.

## Two short lists at a cut

Fix an interior cut and write the measured coordinates as prefix $a$ and suffix $s$. The suffix determines all suffix flags, their decoder contribution $`V(s)`$ and the syndrome $`t=G_{\le j,\gt j}X_{\gt j}`$. This last vector has at most $`2^k`$ possibilities. Given $t$, the prefix flags and their contribution $`U_t(a)`$ can be computed from $a$ alone. Thus $`Y=c+U_t(a)+V(s)`$. All totals are sums in the binary vector space.

Call two totals $`u,v`$ neighbors when $`c+u+v\in S_b`$. Distinct $`u,u'`$ have at most two common neighbors. Their difference must be the difference of graph points. If its first coordinate is zero there are none. Otherwise for first difference $w$ the second difference is $`w x^2+w^2 x+w^3`$, giving at most two choices for the first graph point and hence for $v$. Two choices really occur. At zero offset take both sets of totals to be $`\{0,f\}`$ for a nonzero graph point $f$. Exchanging the two labels supplies all four adjacencies.

Let $T$ be the unnormalized rank truncation of $`M_j`$ and let $P$ project orthogonally onto the column space of $T$. Define

```math
 \ell_u=\sum_{a:U_t(a)=u}P_{aa},\qquad
 \mu_s=\sum_a |T_{as}|^2,\qquad
 q_t(v)=\frac{\sum_{s:t(s)=t,\ V(s)=v}\mu_s}{\sum_{s:t(s)=t}\mu_s}.
```

Use zero for $`q_t`$ when the denominator vanishes. Keep the prefix totals with $`\ell_u\gt\rho=\epsilon/2`$ and the suffix totals with $`q_t(v)\gt\sigma=\epsilon^2/(8R)`$. Call the listed totals heavy and all others light. Denote the lists by $`A_j(t),B_j(t)`$. Since $`\mathrm{tr}(P)\le R`$ their sizes are at most $`2R/\epsilon`$ and $`8R/\epsilon^2`$ respectively.

**Mass missed by both lists.** The earlier [two measures at one cut](sampling-a-dense-score-on-an-already-correlated-state.md#two-measures-at-one-cut) give $`|T_{as}|^2\le P_{aa}\mu_s`$. Using just this entry bound gives a light mass fraction at most $`\sqrt{R\rho+2R^2\sigma}`$ at a fixed syndrome. Indeed square the sum of the light neighboring $`\ell_u`$ and average on light suffix totals under $`q_t`$. The diagonal squares sum to at most $`R\rho`$, and each off-diagonal pair occurs on at most two such totals. Apply Cauchy–Schwarz. To remove the extra rank cost we use the whole projector.

For a suffix total $v$ off its list, let $D$ be the prefix rows whose totals are neighbors of $v$ and off the prefix list. Let $`\Pi_D`$ project onto these rows. A nonzero column of $T$ with this syndrome and total has squared fraction on $D$ at most

```math
 \|\Pi_D P\|^2=\|\Pi_D P\Pi_D\|\le \rho+\sqrt{w_v}.
```

Here the norms are operator norms. Split the compressed projector into blocks by equal prefix total. The block diagonal has norm at most $`\rho`$ because each diagonal block is positive semidefinite with trace at most $`\rho`$. The remaining matrix has squared Frobenius norm $`w_v`$, the sum over ordered pairs of distinct light neighbors $`u,u'`$ of

```math
 W_{u,u'}=\sum_{\substack{a:U_t(a)=u\\[0pt]a':U_t(a')=u'}} |P_{aa'}|^2.
```

The weights sum to at most $`\lVert P\rVert_F^2\le R`$. At fixed $t$ each weight occurs for at most two suffix values, each of mass at most $`\sigma`$ if light. Hence

```math
 \sum_{v\notin B_j(t)} q_t(v)w_v\le2\sigma R.
```

Averaging the norm bound gives at most $`\rho+\sqrt{2\sigma R}=\epsilon`$ by Cauchy–Schwarz. Multiplying by the actual truncated mass of the syndrome and summing costs at most $`\epsilon`$ in total. There is no factor for the number of syndromes.

Restrict the original and truncated amplitudes to the same coordinates giving a graph point missed by both lists. The triangle inequality bounds the original mass on these coordinates by $`(\sqrt{\epsilon}+\sqrt{\tau_j})^2`$. Summing over cuts gives at most $E$ by Cauchy–Schwarz. This also bounds the expected number of missed cuts times the retention indicator, with no assumption that acceptance is determined by the label.

## From the lists to one label

Declare the empty prefix total zero heavy at cut $0$ and the empty suffix total zero heavy at cut $m$, with zero syndromes there. For each retained tape choose the first positive cut $j$ with a listed suffix and then the last cut $i$ strictly before $j$ with a listed prefix. At every strictly intervening cut neither side is listed. The gap $`j-i`$ is therefore at most one plus the missed count on this tape. Its conditional mean is at most $`1+E/p`$.

Record $`i,j`$, their two syndromes and the two listed totals. There are at most

```math
 \frac{m(m+1)}{2}\cdot 2^{2k}\cdot\frac{16R^2}{\epsilon^3}
```

possible records. Conditional on a record, the remaining contribution lies in the span of $`h_{i+1},\ldots,h_j`$. A translate of this span contains at most $`(3/2)2^{(j-i)/2}`$ graph points by the [affine slice bound](fair-cubic-label-entropy-at-any-guard-width.md#a-whole-layer-of-fresh-controls). This step uses only support, allowing arbitrary conditional biases in the intervening block. The entropy of the record plus the mean logarithm of this last bound gives (1).

**When no cut is missed**, one can keep a smaller list of actual graph labels. Now $`i=j-1`$. The later syndrome and the one flag $`X_j`$ determine the earlier syndrome by dropping the last row and adding column $j$ of $G$ on the remaining rows times that bit. For a fixed $j$, later syndrome and bit, take the two lists of sizes $`a,w`$ respectively. Join totals whose sum shifted by $`c+h_j X_j`$ is valid. If $`d_v`$ counts neighbors on the left, the common-neighbor bound gives $`\sum_v d_v(d_v-1)\le2a(a-1)`$. Thus the number of pairs is at most $`w+\sqrt{2w}\,a\le16R^{3/2}/\epsilon^2`$ by Cauchy–Schwarz, also for empty lists.

The union over these adjacent tests contains at most $`32m\,2^k R^{3/2}/\epsilon^2`$ labels and misses retained mass at most $E$ before conditioning. For $`\Delta\le p/16`$ and $`\epsilon=p/(16m)`$ this captures at least three quarters of the retained law. A largest conditional atom at most $`2^{-\gamma b}`$ then requires

```math
 2^{\gamma b}\le\frac43\cdot8192\,m^3 2^k R^{3/2}/p^2.
```

Both arguments are distribution bounds. They do not assume an algorithm to find singular spaces or evaluate all conditional totals from a circuit description.

## Sharp mass, including rare success

Use $`m=2b`$ free flags, zero crossing rank and the identity decoder. For $`0\lt\alpha\le1`$ use this pure state in input-then-output bit order, with the unit field element represented by a single basis bit.

```math
 \sqrt{1-p}\,|0,1\rangle
 +\sqrt{p(1-\alpha)}\,|0,0\rangle
 +\sqrt{\frac{p\alpha}{2^b-1}}\sum_{x\ne0}|x,x^3\rangle .
```

Keep exactly the graph points. The success probability is $p$ and the entropy is $`h_2(\alpha)+\alpha\log_2(2^b-1)`$ with binary entropy $`h_2`$. The sum of the first two terms factors over individual qubits because the words differ in one bit. The normalized squared overlap of this sum with the state is $`1-p\alpha`$ whenever it is nonzero. The largest squared Schmidt coefficient across every cut is at least this much by the singular value bound for a product vector. The zero vector case gives the trivial bound. Therefore $`\Delta/(bp)\le(2-1/b)\alpha`$ for every $`R\ge1`$. With polynomial rank cap and inverse-polynomial or larger success, (2) forces convergence to $`2\alpha`$. At $`p=1/b^2`$ even a vanishing sum of discarded masses permits conditional linear entropy.

For odd $b$, cubing permutes the field since $3$ is coprime to $`2^b-1`$. This gives a direct spectral check. With low bits first in each register put

```math
 N=2^b,\quad d=2^{\min(j,2b-j)},\quad
 w=p\alpha/(N-1),\quad B=(N/d)w,\quad A=1-(d-1)B.
```

At each cut the smaller Gram matrix has diagonal $`A,B,\ldots,B`$. Up to and including the middle cut, distinct graph points have distinct suffixes. The rejected word shares its suffix only with the graph point at $`x=1`$. This adds off-diagonal entries $`\sqrt{(1-p)w}`$ at the two ordered positions between indices zero and one. After the middle cut the two zero-input terms share the same remaining suffix, and distinct inputs have distinct prefixes. This Gram matrix is diagonal. In either case the exceptional eigenvalues must be sorted against the repeated value, even if $`A\lt B`$.

## Controls and scope

[The cut test](../experiments/heavy_partial_sums_on_a_coherent_cubic_tape.py) forms the amplitudes before measuring. The six-control example has valid probability $`105/200`$ versus $`121/224`$ after summing constituent squared norms separately. Exact ranks are $`(2,3,3,3,2)`$ and the syndrome counts are $`(2,4,3,3,2)`$. In forty ten-control tests the sweep finds 140 cuts of positive missed mass, 1,090 positive off-diagonal charges at light totals and 2,351 retained tapes with a gap longer than one. Numerical matrix and entropy checks use tolerance $`2\cdot10^{-9}`$.

[The crossing and spectral test](../experiments/cubic_cut_release_and_schmidt_tail_equality.py) fixes the two end controls of a seventeen-control product tape to one. Fifteen fair controls implement a binary tree over the sixteen graph points with high input bit set at $`b=5`$. The last flag enables the first. For $`R=1`$ and $`\epsilon=4/5`$ the first prefix list contains just the value sixteen and the suffix list is empty. Setting the crossing contribution to zero changes that prefix list to the singleton zero. It misses every one of the 32,768 tapes at this cut, and the resulting adjacent union misses all sixteen actual labels. The correct union contains them all.

The same test compares the sorted formula with 216 direct singular tails at $`b\in\{3,5,7\}`$ to tolerance $`10^{-11}`$. At $`b=511`$, $`R=b`$ and $`p=1/b^2`$, the formula gives ratios $`1.9589194`$ and $`0.7345948`$ for $`\alpha=1`$ and $`\alpha=3/8`$ respectively. Only the small cases materialize the states.

[LightCubicCut](../lean/LightCubicCut.lean) checks the weighted pair count given the two-neighbor bound, the one-column update and the adjacent crossing. [CubicCutGap](../lean/CubicCutGap.lean) checks the gap charge and the summed square-root errors. All five declarations passed Lean 4.19 with Mathlib `c44e0c8e`, trust zero and warnings as errors. The column update reports `propext` and `Quot.sound`. The other four also report `Classical.choice`. The matrix, entropy and sharpness arguments remain written proofs.

The restriction is on a pure tape measured before classical guards and an affine output. A classical mixture over deterministic graph words trivially has rank-one constituents. A nonlinear decoder can cube free input bits directly, and the zero graph point is an immediate witness. The result imposes no decision lower bound, no preparation cost for a supplied state, and no restriction on further coherent processing in a different model.
