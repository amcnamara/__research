# How many joint block reads can miss a false cover?

**A linear number of independent block pairs is necessary in general and sufficient up to a constant factor.** This concerns the distribution of the ordered evaluation multipliers in the [fixed demand construction](one-fixed-pair-of-demand-matrices-for-all-formulas-of-a-size.md). The failure being tested is a pair of words with no common zero at a false input.

On four names the two lists have 22,528 positions each. One whole list plus any 176 positions of the other can have exactly the independent sampler's law while a false formula acquires both first answers with overwhelming probability. The same failure can be hidden from 88 coherent multiplier queries. In the other direction, independence on every 9,327 positions suffices for the existing exponential guarantee if the whole single-prime laws are preserved. With only joint independence on selected positions, 10,318 suffice. The constants bound different constructions. We do not know the optimal fraction.

## The planted distribution

Keep the generated spaces, basis conventions, full rates and [punctured integer transport](when-two-correct-prime-draws-give-a-false-cover.md) of `99e692d11`. Write

```math
\begin{aligned}
d&=14n+8\binom n3,\qquad D=256d,\qquad m=4000\lceil\log_2(D+1)\rceil,\qquad N=Dm,\\[0pt]
s&=99m/100,\qquad Q_q=q^s,\qquad R=(Q_3-1)(Q_5-1),\\[0pt]
K&=\left\lfloor\frac{31N/4000-(n+1)}s\right\rfloor,\qquad 2d\le K\lt D/100 .
\end{aligned}
```

The first $d$ blocks are source positions and $`d\ge66`$. At prime $q$ the upper section $`J_q`$ inserts $s$ digits at distinct sites, possibly different between the primes. Decompose the all-ones block as $`\mathbf1=y_q+J_q(z_q)`$ with $`y_q\in B_q`$ and $`z_q\ne0`$. Install $`y_q`$ at every block with the free local variables and a constant lower polynomial.

1. For each source block choose the desired scaled upper symbol $`h_{q,i}=z_q`$. On each padding block sample a pair of desired nonzero symbols independently between blocks using the transport. It has uniform individual marginals and forbids the pair of negatives of the two lower entries at every shared upper site. Elsewhere at least one lower entry is already one.
2. At each prime independently draw a uniform polynomial $`f_q`$ of degree below $K$ over its extension field, independently of the desired values. This fits the complete coefficient budget. Set the next partial coefficient to zero in the witness, retaining its rows in the printed kernel.
3. At each evaluation point set the multiplier to $`h_{q,i}/f_q(\alpha_i)`$ if the denominator is nonzero. At a zero denominator supply a fresh independent uniform nonzero multiplier. The sampler always outputs a legal pair of lists.

At each prime a root on any given block has probability $`1/Q_q`$. With probability at least

```math
                  1-D(1/Q_3+1/Q_5)
```

all scaled values are realized. This gives the [same active residues](false-covers-with-certified-constant-and-distinct-multipliers.md#identity-multipliers) at both first answers, since the new words are one throughout the source. Take any query position, all other queries neutral, all old variable values equal to $`b-1`$ for trial $b$, and both old padding scalars zero. All eight clauses on every triple are active in the false example. Both positions of the marker admit a full signed extension by the same group counts and packet rule as before. All draws, including root exceptions, still have kernel dimension $`N/100`$ and minimum nonzero check support greater than $`N/262144`$.

## Why the observed laws agree

Given one mask polynomial, the individual padding multipliers on its side are independent uniform nonzero, whether produced by division or by replacement. The same holds conditional on that side's source outputs. The $d$ mask evaluations on the source are independent uniform including zero, by interpolation. Dividing a prescribed nonzero symbol by one such evaluation, with a fresh uniform nonzero output at zero, gives a uniform nonzero symbol. Thus the whole single-prime law is the independent product.

Now reveal **all** desired symbols on both sides, the other polynomial, and all randomness used by the other side. The remaining mask polynomial is still fresh. On any set of at most $K$ blocks its evaluations are independent uniform, by surjectivity of interpolation. The same division rule gives the exact product law on the requested blocks, independently of all the revealed data. Consequently one full list and any $K$ positions of the other have exactly the independent law. This includes arbitrary mixtures of source and padding positions and hence any $K$ paired positions.

One cannot silently discard root exceptions. On the field of order nine fix $`f(0)=1`$ and choose the other two coefficients freely. At the next four points 30 of 81 polynomials hit zero somewhere. Discard those 30 and take reciprocals. Each single-position count among nonzero values is six or seven, and each pair of positions attains only 51 of 64 outcomes. With fresh replacement, counting the independent eight-way coins at the requested positions, all singles and pairs have the same multiplicity 81 per outcome. Just 332 of 512 triples occur.

## The original fair-bit clock

Take $`B=R^D`$ and the same $`\lceil\log_2 B\rceil+N`$ fair bits as in `bd0776b2{/c>. There is an exact implementation on complete cycles of length

```math
                         M=B(RQ_3Q_5)^K .
```

Use $B$ indices for the desired symbols, leaving one spare radix digit per source block, and one ordered pair of field coefficients per degree. If neither polynomial is identically zero, fewer than $K$ replacements are needed on either side. The extra $K$ independent radix digits suffice. Take replacements in order on each side, using different components even at the same index.

If one polynomial is identically zero, the conceptual sampler replaces that entire side independently. The other whole list still has its product law, since the event concerns only the first polynomial. This argument holds in either direction. On the intersection both lists are independently replaced. Inclusion-exclusion therefore gives the original complete-pair law conditional on the union. Use the spare full $B$-index for that independent draw whenever either polynomial is zero. This changes no output law and charges no extra bits.

In each complete cycle all observed marginals above agree exactly with the old enumeration repeated $`M/B`$ times. On the last short cycle keep the old enumeration itself. Since $`RQ_3Q_5\lt2^{8m}`$ and $`100K\lt D`$, the tail has probability below $`2^{-92N/100}`$. Add this to the root bound. The observed laws on the bounded tape agree exactly with the **old bounded tape**. Its law may differ from the ideal uniform product by at most $`2^{-N}`$ in total variation. The table and finite-field arithmetic remain polynomial in $D$.

## Query consequences

The input here is a list oracle. One query returns both nonzero symbols at one position, added reversibly to a target by binary XOR. Alternatively supply an entire fixed side for free and charge one query per position of the other. The algorithm may know the construction, sizes, formula, mark and all deterministic inner spaces. Nobody receives the hidden polynomial, its coins or any other preprocessing depending on the unqueried list.

Every adaptive classical transcript through $K$ calls has the same law by expanding each transcript as an event on its queried positions. A quantum algorithm making $T$ calls has exactly the same averaged output distribution whenever $`2T\le K`$. Indeed put one indicator on each position and possible response. A query matrix is linear in those indicators. The state amplitudes after $T$ calls have degree at most $T$, so a measurement probability uses at most $`2T`$ positions per monomial. This is the [polynomial method of Beals et al., Lemmas 4.1 and 4.2](https://arxiv.org/pdf/quant-ph/9802049#page=4) applied to a finite response alphabet. Intermediate branches can keep a record or use unnormalized probabilities. The argument averages over every branch, with no postselection. In the free-list model the coefficients can depend arbitrarily on the free list, by the joint marginal equality.

On the all-active false formula, independent sampling admits a cover with probability at most $`3\cdot2^{-9N/10000}+2^{-N}`$. The masked sampler admits one with the complementary high probability proved above. Thus a worst-case bounded-error decision of simultaneous coverage on these oracles requires more than $K$ classical calls or more than $`\lfloor K/2\rfloor`$ quantum calls. Otherwise the two average acceptances would be equal despite different correct answers except on the small exceptional events. Reading all $D$ pairs and doing unrestricted computation suffices. This gives a tight order of growth for the query cost. It leaves open how many queries suffice with polynomial processing. A whole row of a check matrix or a clause index in the signed print could depend on many multiplier values. No such read is charged as a single list call in this argument.

## Exact independence with no exceptional output

There is also a positive distribution supported entirely on false covers with a smaller linear observation budget. This is an existence result. The following reweighting may have exponential cost.

Sample the source multipliers independently as in `99e692d11`. Condition on them and prescribe the $d$ evaluations of each mask there to achieve the desired scaled symbols. With $`r=K-d`$ coefficients still free, put $`t=\lfloor r/4\rfloor`$. For each prime separately we can sample such a mask whose padding evaluations are **all nonzero**, with uniform independent nonzero evaluations on any $t$ padding positions. Division by these evaluations has the required observation law. Conditioning on source multipliers first costs no independence, since they themselves were independent and the conditional observed padding law is the same for every source prefix. The full marginal on each prime is still product by the independent uniform padding symbols.

To prove the mask claim fix one field of order $Q$ and let $`p=D-d`$. The free uniform coefficients give uniform independent evaluations on any $r$ of the padding points. Start with this law, retain only nonvanishing evaluations and divide the restricted mass by $`(1-1/Q)^p`$. Denote this possibly unnormalized law by $`\mu`$ on the group of $p$ nonzero field elements under coordinatewise multiplication.

Fix at most $`j\le 2t`$ positions and any nonzero values there. Conditional on these values, the zero-event intersections on up to $`r-j`$ further positions have the same probabilities as for independent uniform field elements. The two consecutive inclusion-exclusion truncations of orders $`r-j-1`$ and $`r-j`$ sandwich the no-zero probability for both laws. They differ by at most $`\binom{p-j}{r-j}Q^{j-r}`$. Since $`(1-1/Q)^p\ge1-p/Q\gt1/2`$, the density ratio of each such marginal of $`\mu`$ against the uniform nonzero product differs from one by at most

```math
                   \delta=2^{D+1}Q^{2t-r}.
```

Take all multiplicative characters involving at most $t$ positions, including the constant. They are orthonormal for the uniform product, and there are at most $`L=2^D Q^t`$. Under $`\mu`$ their Gram matrix $`G_{\chi,\psi}=\int\overline{\chi}\psi\,d\mu`$ differs entrywise from the identity by at most $`\delta`$ since each product is bounded by one and uses at most $`2t`$ positions. The maximum absolute column sum of the difference is bounded by

```math
      L\delta=2^{2D+1}Q^{3t-r}\le1/4 .
```

Indeed $`D\le256r`$, $`Q\ge2^s`$ and $`s\ge3960`$. The geometric series for the inverse gives $`\lVert G^{-1}e_0-e_0\rVert_1\le1/3`$, where the coordinate zero denotes the constant. Multiply $`\mu`$ by the real part of the character sum with coefficient vector $`G^{-1}e_0`$. This factor is everywhere positive. Its mass is one and all its other listed moments vanish by matrix multiplication and closure under conjugation. These moments specify the uniform product on each requested subset. The law lifts back to the sampled polynomials, since the reweighting used only their evaluations.

On five padding points over the field of order nine, prescribe the constant coefficient one and use four more coefficients. Weighting by unordered pair counts after scaling by the five interpolation coefficients gives an exact two-position example. The 3,641 nonvanishing masks receive weights from 322 through 384. Each of the 64 cells at each pair of points has weight 18,711, against unweighted counts of 56 or 57. Triple weights range from 2,280 to 2,664. This finite instance uses the same moment principle with more degrees tested than the conservative asymptotic guarantee.

## How much independence restores the existing proof?

Suppose now that for any $u$ distinct block indices the paired multipliers there have the ideal product law. For each fixed message pair use tests in $u$ blocks, chosen from the locations where the relevant upper polynomials are active. The selection depends only on the messages, before the multipliers are drawn. The case with both polynomials zero is deterministic and handled by the original construction.

Use the [same message counts and active positions](certifying-linear-check-support-at-both-demand-primes.md#pricing-the-new-pairs). In the following table the message count is at most $`3^{aN/10000}5^{bN/10000}`$. Each selected block supplies at least $`cm/100`$ independent digit tests, of survival probability $p$ before excluding zero symbols. The last column uses four names.

| Active upper polynomials | $a$ | $b$ | $c$ | $p$ | Inherited minimum blocks |
| --- | ---: | ---: | ---: | ---: | ---: |
| Both | 101 | 101 | 98 | $`14/15`$ | 9,437 |
| Ternary only | 101 | 23 | 9 | $`2/3`$ | 9,735 |
| Quinary only | 23 | 101 | 19 | $`4/5`$ | 10,496 |

For both active polynomials use the intersection of the two upper supports on the blocks where neither vanishes. If only one is active use the other prime's old-zero pads. There its lower word has at least $`m/10`$ or $`m/5`$ zeros and at most $`m/100`$ sites lie off the active upper support. Even the smaller pad class leaves more than $`(127/256-1/100)D`$ active blocks. All thresholds below fit.

The original coarse conditioning loss was $`2^{5N/10000}`$. To keep each term strictly below $`2^{-9N/10000}`$, the minimum integer for that numerical estimate is

```math
 1+\left\lfloor D\,
 \frac{a\log 3+b\log 5+14\log 2}{100c\log(1/p)}
 \right\rfloor .
```

The three fractions of $D$ before rounding lie respectively between 418879611 and 418879612, 432099034 and 432099035, and 465891672 and 465891673 billionths. With exact individual product lists the last two terms already have their old estimates without any paired tests.

One can also use the actual nonzero-conditioning loss. It is at most $`2^{u/1000}\le2^{N/4000000}`$, since each factor is at most $`10001/10000`$ and $`10001^{2000}\lt2\cdot10000^{2000}`$. Replacing 14 by $`9+1/400`$ in the numerator's coefficient of $`\log 2`$ shows that $`\lceil0.414D\rceil`$ blocks suffice with the individual product laws and $`\lceil0.458D\rceil`$ without. In both cases the ideal simultaneous error is below $`3\cdot2^{-9N/10000}`$. A global total variation perturbation of the sampling law adds its distance once. Small additive errors on individual subsets do not automatically give that conclusion after the message union.

## Exact finite comparison

```sh
python3 -B experiments/independent_block_reads_of_coupled_demand_multipliers.py
python3 -B experiments/check_paired_block_independence_on_planted_demand_covers.py
lean --trust=0 -DwarningAsError=true lean/MaskedMultiplierBudget.lean
```

The [sampler](../experiments/independent_block_reads_of_coupled_demand_multipliers.py) at `1eda7fba7` tests a zero polynomial, an isolated zero requiring replacement, a constant successful mask and the unchanged last cycle. The tiny clock control uses extra bits since the asymptotic coefficient-rate inequality does not hold at three blocks. The [integer checks](../experiments/check_paired_block_independence_on_planted_demand_covers.py) at `76a8858ba` include all the field-of-nine tests above and enclose the logarithms by the rational series for twice the inverse hyperbolic tangent with a geometric tail.

For three blocks, one prescribed source block, $`K=2`$ and upper alphabets of orders 9 and 25, each block returns one of 192 pairs. The complete cycle has 13,209,037,701,120,000 indices. Condition the first pair to be $`(1,1)`$. Every other first answer is equivalent by independent global multiplication of each list by a nonzero scalar. The invariance follows by inverse scaling the two polynomials and scaling all fresh replacements. The checker counts the other two pairs directly over all possible slopes and intercepts consistent with that first response, including zero and its replacement.

In the resulting table the independent reference count is 50,625 per cell. Counts range from 11,073 to 202,561. Summing away any one answer at any of the three positions gives exactly 405,000 for a ternary omission and 1,215,000 for a quinary omission. This uses the global scaling when the first position is omitted. The full total variation distance is $`2124781/14580000`$. This is a comparison of sampler outputs. No formula is encoded in those three blocks.

For a concrete two-call distinction, target the answer $`(1,1)`$ at all three positions. Call the oracle on a uniform superposition of addresses zero and one. Measure the data projection onto the target. On a hit, measure the address in the plus and minus basis. Write $x$ and $y$ for the two target indicators. The unconditional masses of the two scored outcomes are $`(x+y)^2/4`$ and $`(x-y)^2/4`$. Keep the score of plus one or minus one only on a third-position hit from the second call. Score zero otherwise. Accept for plus one, reject for minus one and use a fair coin at zero. The mean score is the triple indicator. Its all-target cell has count 27,265, giving absolute acceptance difference $`73/2239488000`$. Thus one quantum call has zero advantage on the ideal example and two suffice for a nonzero advantage.

[Lean 4.19](../lean/MaskedMultiplierBudget.lean) verifies `replaceBoth`, `lastTail`, `reweightSlack` and `activeSupply` with trust zero and at most `propext` and `Quot.sound`. These cover inclusion-exclusion of counts, the large clock inequality, the exponent slack and availability of enough blocks. The field laws, character interpolation, query comparison and message bounds are mathematical arguments.
