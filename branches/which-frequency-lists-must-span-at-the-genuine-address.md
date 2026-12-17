# Which frequency lists must span at the genuine address?

On a [masked old source](a-guess-at-any-reprinted-site-for-the-genuine-address.md), the true word may be spread over many different frequency lists. Here is a way to use **every displacement of that word** to obtain necessary linear constraints on the address. It allows measurements individually far too short for direct recovery. There is a testable sufficient condition for search. On the masked grammar investigated below the necessary constraints alone leave every address possible.

## All displacements at once

Fix a unique old word $x$, write $`X=(1,x)`$, and use an auxiliary public reprint indexed by a uniform $k$-bit seed $q$. The seed is for the test. Keep it separate from the [actual measured addresses](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source). One can also freeze other public coins in advance. Suppose on each seed the reprint has $N$ binary names and a unique satisfying word

```math
                  y_i(q)=c_i(x)+q\cdot M_i X.
```

Here $`M_i`$ are public binary matrices fixed across the seeds and $`c_i(x)`$ may be arbitrary hidden bits fixed across them. The construction of a reprint, all its names and all maps must be polynomially bounded and effective. There is no access to a satisfying extension. Let $`L(q,y)`$ count violated clauses, with at most $m$ clauses at every seed. Pool the exact coefficients before making any tests,

```math
 L(q,y)=H_0(q)+\sum_{\lambda\ne0} H_\lambda(q)(-1)^{\lambda\cdot y},
 \qquad
 \widehat H_\lambda(p)=\mathbb E_q H_\lambda(q)(-1)^{q\cdot p}.
```

For proper ternaries only subsets of at most three names occur. Take any polynomial bound $b$ on the number of nonzero supports, for instance $`\sum_{i=1}^3\binom Ni`$. Write $`M_\lambda=\sum_i\lambda_i M_i`$, $`d_\lambda=\lambda\cdot c`$ and $`p_\lambda=M_\lambda X`$. For every nonzero binary displacement $s$,

```math
 1\le\mathbb E_q[L(q,y(q)+s)-L(q,y(q))]
     =-2\sum_{\lambda\cdot s=1}(-1)^{d_\lambda}\widehat H_\lambda(p_\lambda).
                                                                    \qquad (1)
```

The inequality needs uniqueness. The identity is just character cancellation. In the single-clause version a flip of all three literals detects the all-true corner, which is missed by the [six singleton and pair terms](six-terms-that-would-force-a-genuine-address-gap.md). Indeed the sum of the three singleton characters and the triple character is $`-4`$ at that satisfying corner and zero at the other satisfying corners. Even if another clause cancels some of these terms, (1) still holds after pooling.

Call a label strong at the true word if

```math
       (-1)^{d_\lambda}\widehat H_\lambda(p_\lambda)\le-1/(2b).
```

The strong labels span the whole $N$-dimensional space. Otherwise take $s$ annihilating them. The remaining terms would give strictly less than one in (1). This prices cancellations across every assignment of positive and negative signs on other terms. The same reasoning suffices if each fixed nonzero displacement produces a violation on at least a known fraction $`\delta`$ of seeds, with threshold $`-\delta/(2b)`$.

## A public linear test

For each label list the large Walsh coefficients of the public function $`H_\lambda/m`$. A call computes the entire reprint on its input seed. A binary clause sign table, or one uniform padded clause followed by its three truth coordinates, gives the required coefficients. Use [Goldreich and Levin, Lemmas 1 and 4](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=4) on the seed, or [the batched implementation](recovering-the-old-word-from-shifted-address-pairs.md), and check proposed coefficients by fresh draws. For example require all magnitudes at least $`1/(2b)`$ before normalization by $m$, estimate within $`1/(16b)`$, and retain candidates with estimated magnitude at least $`3/(8b)`$. Charge both signs, all labels and all trial frequencies. There are polynomially many calls since the inverse normalized threshold is $`2bm`$. Repeat sufficiently often and use a union bound for failure probability at most $`1/8`$ in total. All signs retained on this good event are correct. Exact evaluation of a coefficient on one seed uses the dyadic clause expansion. A sign of mean proportional to that coefficient can use a power of two between $m$ and $`2m`$ as denominator in place of $m$, adjusting thresholds. This pays for fixed-length random tapes even on failed trials.

Include the triples $`(\lambda,p,d)`$ with retained coefficient at $p$ and the unique bit $d$ making its signed value negative. Thus the public list includes every true strong triple. Let $U$ be its binary span in $`N+k+1`$ coordinates. By linearity and (1) the entire graph

```math
       \{(\lambda,M_\lambda X,\lambda\cdot c):\lambda\in\mathbb F_2^N\}
                   \subseteq U .                                    \qquad (2)
```

In particular, for every row $`(s,u,z)`$ of a basis of $`U^\perp`$ impose the linear equations

```math
                   s_i+u\cdot M_i X+z c_i=0
                   \quad(1\le i\le N).                              \qquad (3)
```

The $`c_i`$ may be provisionally free variables. Remove any triple whose own equations $`M_\lambda X=p,\ \lambda\cdot c=d`$ are inconsistent with (3) and any other public affine requirements. Repeat until stable. Even if the list is extended by mistakes in irrelevant positions, this only needs inclusion of all true strong triples. Each strict iteration removes a candidate. The rules also work under a proposed measured value $`QX=z'`$ by adding that equation before pruning. Rank failure on the first $N$ coordinates of $U$, or an affine inconsistency, excludes the proposal on the good event.

Several ways to pay for the remaining uncertainty follow.

* If a logarithmic number of free bits suffices to enumerate the projected $X$-space, verify the list on the old formula. A correct word yields every genuine measurement.
* If the labels whose maps have rank less than $`\dim X-K`$ span a proper subspace, some strong triple has a map of at most $K$ missing dimensions. Try each such triple separately, enumerating at most $`2^K`$ possibilities per trial. Here $`\dim X`$ denotes the padded vector length. With logarithmic $K$ this is polynomial. More generally try all constant-size tuples if every spanning subset of labels contains such a tuple whose stacked map has at most $K$ missing dimensions. Full individual rank is unnecessary.
* Even when many bits remain free, an exclusion of the wrong measured bit on an inverse-polynomial fraction of draws is enough. Return the equality sign against the surviving bit, or zero when both or neither survive. Its matched uniform mean is zero. The true mean loses at most twice the error probability. Pay for all guesses and calls with error smaller than a fixed fraction of the promised rate, using more repetitions. This gives [signed extraction](recovering-the-old-word-from-shifted-address-pairs.md), followed by the usual verification and isolation. No invalid or off-promise draw can cause a false acceptance.

A simple boundary is a reprint fixing each bit $`y_i=q_i x_i`$ by a padded pin, when these bits can already be computed. Each nonconstant support is a singleton and its table has just one nonzero frequency, $`x_i e_i`$. All measured directions are at most rank one and (3) recovers every $`x_i`$. This control tests aggregation and does not offer a way to compute the pins.

## When each table reports only a short projection

Pack $x$ in the coefficients of a polynomial $P$ of degree at most $D$ over a binary field of polynomial size $`q_0`$, using a public basis and padding, with $`1\le D\lt q_0`$. For a field position $a$, let $`B_a`$ include any labels whose map $`M_\lambda X`$ determines $`P(a)`$ by a public affine function. Find these by row reduction. Let $`r_a`$ be the rank of all retained labels outside $`B_a`$. Modulo that span the true labels inside $`B_a`$ must supply $`N-r_a`$ dimensions. Each candidate value $v$ can therefore be tested by keeping only the triples in $`B_a`$ giving value $v$, retaining the labels outside as well, and checking projected rank. Equivalently put the proposed value into (3) and apply the full pruning rule. Keep the surviving list $`T_a`$. For the rank test alone,

```math
        |T_a|\,(N-r_a)\le
        \#\{\text{retained triples with label in } B_a\}.
```

Indeed distinct candidate values require disjoint triples inside the set. There is no independence assumption on the positions.

Here is one sufficient price without a uniform bound on the list lengths. On nonempty lists take weight $`1/|T_a|`$ per entry. If

```math
                      \sum_a 1/|T_a|\gt D
```

with inverse-polynomial slack, recover a list containing $P$ by the [weighted interpolation calculation](when-distinct-measurement-rows-give-the-same-advantage-for-every-symbol.md#a-price-for-a-chosen-family-of-measurements) from [Koetter and Vardy, Theorem 3](https://www.site.uottawa.ca/~zhcheng/RS_soft_decision.pdf#page=5). Indeed the true score and sum of squared weights both equal the displayed sum, so the score exceeds the square root of $D$ times that norm squared. Scale the weights to integer multiplicities by a sufficiently large polynomial and round down as there. The resulting interpolation, extraction, padding and final verification cost polynomial time. An empty list can trigger failure of this trial. As throughout, the size condition must hold on enough draws **together with retention of the true word**. It is a hypothesis on the public lists, not a guarantee from uniqueness.

## Why the full span can hold even on every wrong word

Use the [three-mask grammar](a-guess-at-any-reprinted-site-for-the-genuine-address.md). Arrange that each old name appears with each sign among the first two positions of clauses. Rotating all clauses of a formula with both signs at every name suffices. The rotation is before introducing the new majority names. Freeze the first affine mask row and allow the second and third to vary. For a given formal old payload $x$, valid or otherwise, write $r$ for its first mask. Every site is now affine in the two varying rows with slope linear in $X$. For instance a running prefix uses coefficients from one varying row times $`x_i+r`$ or $r$, plus an offset from another mask. For the first chain only the offset varies. Varying **all three** rows would in general give quadratic dependence on the seed and is not needed here.

Evaluate the prescribed values on an arbitrary payload. Consider the true-frequency signed coefficients, even if this payload fails old clauses. First take a clause with unmasked literal bits $`a,b,c`$ and let $`h=a\lor b`$. Its bridge name carries $`h+r`$, while the literals on the corresponding input names have values $`a+r,b+r,c+r`$. The three majority checks are complementary clause pairs on each pair of votes among $`a+r,b+r,1+r`$, with bridge output $`h+r`$. In unmasked notation the violation count for each vote pair $`u,v`$ is

```math
       \big(1+(-1)^{u+v}-(-1)^{u+h}-(-1)^{v+h}\big)/4.
```

The last check is the not-all-equal condition on $`h,c,0`$. Its violation indicator adds $`(1+(-1)^{h+c}+(-1)^h+(-1)^c)/4`$. Thus the pair of the bridge and the first mask has signed contribution $`3(-1)^h/4`$, and the pairs with the first two input names have contributions $`-2(-1)^{a+h}/4,-2(-1)^{b+h}/4`$. The masks cancel on those pairs. These contributions cannot be canceled by a different clause because the bridge is private and the three original names distinct. No measurement chain uses the bridge.

Every original input name connects to the first mask through its occurrence as a true first or second literal, using two negative pairs. Every remaining bridge has both first literals false and connects through either input. All these edges are strong at this payload. A displacement annihilating them must therefore be a common bit on the first mask, all payload names and all bridge names.

Next consider each step of a measurement chain. Its copy or XOR violation is a constant minus half the parity character on the corresponding two or three names on the seeds activating it. These supports are private to the step. On the prescribed values its signed contribution is $`-1/2`$ times the activation probability, since the wiring is correct for **all** payloads. The nonzero probabilities are one or one half. The end equations have the corresponding known constant-bit sign and contribution $`-1/2`$. Thus these supports too are strong. On the first chain a displacement propagates its offset with a toggle by the common displacement each time an input is used. The final correction using the first mask makes the number of such toggles even. The end XOR therefore forces the common displacement to zero. The other chains then propagate their respective offsets unchanged, and the end XORs force the other mask displacements to zero. Every displacement coordinate vanishes.

Consequently **every** formal payload has full negative rank, even with exact frequencies and signs at its own prescribed values. This also defeats (2) and the associated pruning alone. For any one payload its own strong triples span its entire graph and witness their mutual consistency through all rounds. Requiring actual clause satisfaction, or using the quantitative inequalities (1) in place of merely their spanning consequence, can distinguish more.

## Exact check on the signed pair

Run `python3 -B experiments/following_the_true_frequencies_on_the_masked_address.py`. [The calculation](../experiments/following_the_true_frequencies_on_the_masked_address.py) first recovers all 20 bits of the rank-one pin control. On the masked grammar at three old bits it checks the pooled coefficients by every seed. At six bits it uses the exact table changes at each use or copy, including the end signs. The 218 nonzero supports give 246 candidates. All 64 payloads have strong rank 72. The span of all their lifted bases has dimension 85 in 87 coordinates and coincides with the public span.

Only word nine satisfies the old clauses. The signed trial uses that same six-bit formula as its source. It does the 72-name masked calculation separately, before considering the [reduced signed layout](../experiments/checking_eight_equal_gains_on_the_signed_public_diagonal.py) with 1,110,940 names and 4,614,885 clauses. Both physical words pass. The first five aggregate readings have rank five on the payload bits, and their actual address is 13. Project the 64 separately retained payloads by those five rows. Each proposed address receives two payloads, including the true address. This counts candidates before checking the original clauses. Only the actual address has a satisfying payload. The count gap is zero and the test has no claim to reconstruct the masked grammar from the anonymous print. A direct check of the original clauses is an immediate bypass at this size. The failure is specific to these necessary tests and gives no bound on public search.
