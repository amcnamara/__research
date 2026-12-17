# Matching the small observations on one side of a printed parity

December 17, 2026. BIAS, family 947, r1882.

**The true input can ask for less than chance.** There is a public restriction on the outputs for which the exact common guarantee is about $`1/\log k`$. It is computable and attainable without the old clauses. Beating it by **any inverse polynomial** on the actual signed pairs would imply $`\mathrm{NP}=\mathrm{RP}`$. This is a restricted alternative to trying to beat the two constants at $`1/2+\Theta(\sqrt k/m)`$. The new step is an exact simultaneous substitute, even after restricting to the keys where a dense exterior parity agrees. No genuine improvement has been obtained.

## From a response test to pricing the losses directly

First consider the [previous response](what-more-than-half-a-response-costs-on-the-genuine-pair.md#definitions-and-test) at $`t_i=1/2`$. We can already lower the genuine requirement there by using **positive** weights $`1+T`$ in place of the negative tilt used to study optimization. Keep the previous test (2) on the same parity. Score zero at failed distinctness and take the uniform denominator $`m^{26}`$. On a typical fixed part each passing output, even after fixing any of its [invariant variants](when-renaming-only-the-old-clauses-recovers-the-word.md#the-packet-test), has weighted fresh **agreement sign** at least


```math
         B_{\mathrm{corr}}+Z_{\mathrm{corr}}
           \ge -O_h(\sigma)+(1/2+\gamma)\Gamma-O_h(\Gamma/k+\sigma)
           \ge \Gamma/3 .
```


This uses (7) there and the ordinary upper bound on success, with $`\sigma=\sqrt k/m=o(\Gamma)`$. Suppose on every large promised print at least an inverse polynomial fraction of reader tapes pass and conditional on passing they separate the true words with probability at least $`1/2-\Gamma/20`$. During the [old-clause reprint comparison](when-renaming-only-the-old-clauses-recovers-the-word.md#retaining-one-component-on-a-slice) use the sign favoring separation, times $`1+T`$, and zero out failed gates on both sides. Write $p$ for the expected passing mass across **all** reprints and tapes, including those with invalid key. Every valid reprint is promised on the fixed part in use, so $p$ is inverse polynomial or larger. The real term is at least $`-p\Gamma/5`$ since the weights are at most two. The substitute is at most $`-p\Gamma/3`$, including the fresh evaluations of outputs seen on invalid reprints. Subtraction and the cited slice decoding therefore give verified search. This avoids needing any genuine excess on top of chance. It still requires success on a condition that costs the ordinary reader more than that much.

We next solve the public pricing problem exactly for a different way of forcing such an agreement loss.

## Which reports and which addresses

Take the [ordinary full-wiring setting](when-renaming-only-the-old-clauses-recovers-the-word.md#fixed-data-and-conclusion), $`c=1`$, $`m=2^k`$, $`d=2^{\lceil\log_2 k^2\rceil}`$, $`r=2k`$. Write $`x,x+v`$ for the two diagonal bit vectors on a valid key. Their binary sum $v$ has weight $r$. Use physical signs throughout, so $x$ can include fixed polarity offsets. Choose a public mask $A$ of weight $`d/2`$, the first half of the diagonal names in physical order, with layout fixed before the late draw. Set


```math
      \mathcal D=\{a\in V:(-1)^{A\cdot v_a}=1\},\qquad
      l=\left\lfloor\frac{k}{100\lceil\log_2 k\rceil}\right\rfloor.
```


Thus $A$ **agrees across the pair** on $`\mathcal D`$. We do not require either endpoint separately to have any one parity. The ordinary generator gives $`|\mathcal D|/m^{26}`$ bounded below on the event proved below.

The output still has the required form, a physical parity with an optional truth table on at most a fixed $h$ named positions. For this comparison restrict its use as follows.

* The parity includes the mask $A$. After removing it, arbitrary common summands in the parity are harmless. Require the remaining sign, up to common summands, to be a function $`f(x)\in\{-1,1\}`$ of Fourier degree at most $l$ on the diagonal cube. Use this condition on the **whole** residual sign including the table. Allow $f$ to depend on the print and the tape.
* More generally use this condition for each fixed index of the cited invariant variants. There must be one such function across all valid keys in the variant, giving residual pair product $`f(x)f(x+v)`$. The condition is a guarantee on the output. The decoder only evaluates its variants. It needs no Fourier expansion as input.
* Sufficient physical syntax is a residual parity and correction on array cells including aliases that together use at most $l$ diagonal vertices. Table positions can also read old letters, treated as constant parameters in a fixed variant by using their actual old masks. Those masks are permitted by the [availability proof](when-renaming-only-the-old-clauses-recovers-the-word.md#availability). Complements and fixed signs only change the functions on the cube. There is no allowance here for an arbitrary correction that inspects hit indicators or other address data unless the stated condition holds.

This restriction prices a specific reader class. It does not impose a computational bound on how the reported function is **chosen** for the common-law upper bound.

Define

```math
   p_l=\frac{\sum_{j\ \mathrm{odd}}\binom lj\binom{d-l}{r-j}}{\binom dr}.
                                                                      \qquad (1)
```


The sum uses feasible intersection sizes. The exact optimal simultaneous separation on $`\mathcal D`$, and also on $V$, for distributions over fixed eligible variants is $`p_l`$. These are single distributions over reports independent of the key. In particular there is **one** public distribution on the keys in $`\mathcal D`$ with average success at most $`p_l`$ for every such variant. These statements hold with probability tending to one on the fixed part. In contrast, a uniform polynomial reader can observe the old clauses. The transfer below compares it to the exact value on the genuine prints.

## Matching the moments exactly

We need only elementary inclusion counts. Let $S$ run through subsets of the $d$ coordinates of size at most $`2l`$, and $I$ through sets of size exactly $l$. Regard $v$ as a set of sites. For a valid oriented pair take the column of features

```math
            f_{S,I}(x,v)=(-1)^{S\cdot x}{\bf1}_{I\subseteq v}.
                                                                      \qquad (2)
```

In this calculation $`f_{S,I}`$ denotes a feature, distinct from a reported sign. The dimension $N$ is bounded by $`(2l+1)d^{3l}\le m^{1/10}`$ at large sizes. Both orientations remain on the list even if their columns coincide.

The target law is uniform $x$ independent of a uniform $r$-set $v$. It has **no condition** on $A$. Denote the column mean by $`\mu`$ and its uncentered second moment by $G$. Both are rational. Orthogonality in $x$ gives identical diagonal blocks of $G$, one per $S$. In the block on $`I,J`$ write $`j=|I\cap J|`$. The entry equals

```math
   \frac{\binom{d-2l+j}{r-2l+j}}{\binom dr}
    =\sum_{i=0}^l \frac{\binom{d-2l}{r-2l+i}}{\binom dr}\binom ji .
                                                                      \qquad (3)
```

The identity follows by choosing the missing elements in a set of size $`d-2l+j`$. For each $i$, the matrix with entries $`\binom ji`$ is a Gram matrix of membership in the lists of $i$-subsets. At $`i=l`$ it is the identity. Thus the smallest eigenvalue is at least

```math
      g=\frac{(r)_l(d-r)_l}{(d)_{2l}}\ge (r/(4d))^l\ge m^{-1/40},
                                                                      \qquad (4)
```

using falling factorials. The factor $`d-r-l+1`$ and the factor $`r-l+1`$ are at least half their respective unadjusted sizes $d$ and $r$.

Compute $`\widehat\mu,\widehat G`$ on uniform keys of $`\mathcal D`$, choosing either endpoint first with equal probability. Both arrays differ entrywise from the targets by $`O(m^{-1/2})`$ with probability tending to one. Here are details on the conditioning.

1. Use denominator $`m^{26}`$ and zero off $`\mathcal D`$ before dividing by its empirical mass. At one measured point, conditional on distinctness the toggle is a uniform $r$-set. The initial latent bits are uniform independently and this holds also after swapping endpoints. As in the [ordinary comparison](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels), reason in generating coordinates even before imposing the public checks. The event of failed acquisition or a vanishing endpoint may be discarded for this high-probability statement.
2. The indicator of pair agreement is $`(1+(-1)^{A\cdot v})/2`$. For each entry, including the normalizing mass, it is enough to bound the additional term on containing some set of at most $`2l`$ sites. Conditional on that containment the remaining $`r-j`$ positions, for $`j\le 2l`$, are uniformly distinct in the remaining $`d-j`$ sites. The mean sign in that population has magnitude at most $`j/(d-j)`$. The [distinct product estimate](when-a-large-fresh-address-advantage-still-leaves-the-genuine-gap.md#signed-products-with-distinct-sites) with means clipped below at $`1/64`$ bounds the absolute sign mean by $`O(64^{-(r-j)})=o(m^{-5})`$. The collision factor is bounded since $`r^2/d=O(1)`$. The contribution from the $x$ character is zero or one. Thus before division the expectations are the target entries times $`(d)_r/(2d^r)`$, up to this same error. The multiplier stays bounded below by a constant.
3. For each fixed measured suffix, values at any two different roots are independent. Use the [independence of the high lists](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator) and the independent low polynomial evaluations through two points. Hence the variance of an average over roots is at most $`m^{-2}`$. Averaging over suffixes does not increase that bound by convexity of the square. At tolerance $`m^{-1/2}`$ the union cost is $`O(N^2/m)=o(1)`$. Division by the retained fraction now proves the claimed estimates. The fixed order only determines the balanced mask. We never choose that mask in response to the lists.

The empirical second moment is invertible, since its operator norm perturbation is at most $`O(N m^{-1/2})=o(g)`$. Solve exactly for $b$ and apply the following density on oriented pairs under the empirical law.


```math
           b=\widehat G^{-1}(\mu-\widehat\mu),\qquad
           w(x,v)=1+\sum_{S,I} b_{S,I} f_{S,I}(x,v).                 \qquad (5)
```

The change in density is uniformly at most $`O(Nm^{-1/2}/g)=o(1)`$ by Cauchy–Schwarz. The new mean is exactly $`\widehat\mu+\widehat G b=\mu`$. The constant function belongs to the span, by summing the features at empty $S$ and dividing by $`\binom rl`$. Thus the mass is one. Every smaller inclusion test times any of these same characters also belongs to the span. For $J$ of size below $l$, sum (2) over $I$ containing $J$ and divide by $`\binom{r-|J|}{l-|J|}`$.

Average the two weights at each key when testing an unordered separation. This gives one probability distribution on $`\mathcal D`$ before seeing any reported cut. All entries are available from the [signed erased table](when-renaming-only-the-old-clauses-recovers-the-word.md#learning-the-alternatives-from-the-erased-clauses). Its names can be consistently complemented without affecting this construction since the target has uniform independent initial bits. Counts, factorials and the rational system have polynomial size. After common denominators are cleared, determinant bounds give polynomial bit lengths for elimination. Use polynomial caps and decline if the reconstruction, solve, density or normalization checks fail.

## The sharp price and the genuine transfer

On $`\mathcal D`$ the sign product for a variant equals $`f(x)f(x+v)`$. Expand the two factors into characters of degrees at most $l$. Each summand has the form

```math
                      (-1)^{S\cdot x}(-1)^{J\cdot v},
               \qquad |S|\le 2l,\quad |J|\le l ,
```

up to a scalar. Expanding the second sign as a product of $`1-2{\bf1}_{i\in v}`$ uses precisely the smaller inclusion tests covered by (5). Consequently the mean is **exactly** that under the target law. There is no dependence on the magnitude of the coefficients. Under that law, orthogonality in $x$ gives separation probability

```math
                        \sum_J \widehat f(J)^2 p_{|J|},
```

where $`p_j`$ is (1) with $j$ sites in place of $l$. This is at most $`p_l`$. Indeed on adding a site to a set of size $j$, the gain is $`r/d`$ times the expected sign on that set for a uniform sample of $`r-1`$ out of the remaining $`d-1`$. By the union bound the latter sign mean is at least $`1-2j(r-1)/(d-1)`$, positive throughout this range. Thus $`p_l=(1+o(1))lr/d=o(1)`$.

For the matching lower bound, add to $A$ the parity of a uniform $l$-set of diagonal names. Every actual pair of distance $r$ has conditional success $`p_l`$ when $A$ agrees, and $`1-p_l\ge p_l`$ when it disagrees. The exact distribution has polynomial support and rational weights. With hard caps on fair bits use enough bits to round with arbitrarily small inverse-polynomial loss. The pricing theorem concerns the rational law. The lower bound on promised prints uses the public diagonal identification.

Now suppose a uniform polynomial-time reader with the output condition above attains $`p_l+\delta`$ on the **genuine pair** for every sufficiently large promise, with $`\delta`$ bounded below by an inverse polynomial. It even suffices to assume this on the members in $`\mathcal D`$ of the old-clause reprint orbits on typical fixed parts, for every old unique source. Use the original weight-slice and packet checks on the fixed part. For each old permutation and complementation run the reader, keeping the genuine index of its early readings in the analysis. Weight the separation bit by the averaged (5) on $`\mathcal D`$ and by zero elsewhere. The denominator includes all reprints and tapes. The true term has expectation at least

```math
                         (|\mathcal D|/m^{26})(p_l+\delta)
```

by uniformity of the old mask and full measurement rank. For a fresh uniform key keeping that index the term is at most $`(|\mathcal D|/m^{26})p_l`$ by (5). The fresh calculation includes outputs of calls whose actual key lay outside $`\mathcal D`$. For this reason require the output restriction on **all** calls used here. The explicit syntax with old letters can use the original fixed coding of those letters in the reprint reduction. A syntactic restriction can also be enforced by replacing an ineligible output by the mask $A$ on the reconstructed layout. For a semantic restriction on the sign we assume compliance, without a recognition claim.

Weights are bounded by two on good fixed parts, or enforce this as a public check. The [nonzero key frequency extraction](when-renaming-only-the-old-clauses-recovers-the-word.md#retaining-one-component-on-a-slice) now applies directly after division by two. Only the constant frequency of the key is removed by taking the fresh term. All displayed separations at proposed indices are evaluable on the table. All packet, shift, mask and inverse slice costs there remain polynomial, and candidates are verified. Sampling fixed parts and using isolation as there gives $`\mathrm{NP}=\mathrm{RP}`$ under the asserted genuine improvement. This comparison does not presume availability of the true key to the reader.

At the other extreme, verified direct search on a typical print can select a single changed site to add to $A$ on an agreeing pair and leave $A$ alone on a disagreeing pair. Hence no argument on common laws alone precludes the gain. Even on the restricted outputs the actual choice is the unresolved dependency.

## Checks

The [finite test](../experiments/reweighting_the_small_exposures_on_the_same_diagonal.py) checks (3) and the inclusion part of (5) with $`d=20,r=6,l=2`$, a balanced mask, uniform independent initial bits and nonuniform toggle mass proportional to four plus the indicator of a marked site. At 19,320 agreeing toggles the positive density ranges from $`579554/1229775`$ to $`6401797/5902920`$. All 190 pair probabilities become $`3/38`$ exactly. The odd probability for two sites is $`42/95`$.

A first test at $`d=16`$ failed positivity for a reason independent of rounding. At $`r=6`$ the target count in the first half has mean three and variance one. On even counts the squared distance from three is at least one, so exact matching through degree two forces zero mass on counts zero and six.

On the [eight actual signed pairs](what-more-than-half-a-response-costs-on-the-genuine-pair.md#checks-and-limits) the script checks the same reprints of 4,614,867 clauses. Here $`d=8,r=4,l=1`$ are reduced parameters. The balanced mask 90 agrees just at toggles 60 and 102. Site two counting from zero changes at both. Hence one fixed addition wins at both, whereas the uniform one-site choice wins with probability $`1/2`$ at each of the eight. This is an adverse check on assuming exact balancing at small order.

[Lean](../lean/MatchingAllTheSmallTernaryExposures.lean) checks the mean correction from its linear system and the lower bound for an identity plus nonnegative rank-one summands. Both declarations pass Lean 4.19 at trust zero with standard axioms. The inclusion identity, concentration, restriction to the grammar and transfer are handwritten. The result supplies neither a successful general reader nor a separation.
