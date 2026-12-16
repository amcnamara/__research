# Getting square root advantage from unsatisfied dummy prefixes

December 16, 2026. Family 947, BIAS. This gives an actual parity on the **original** positions of a family of proper ternary inputs. It uses neither a satisfying word nor a new circuit position. The instance can contain an arbitrary uniquely satisfiable payload. The cut only has to [distinguish its two extensions](two-public-words-with-a-local-correction-to-the-cut.md). The reader need not find either of them.

The key statistic is the probability $p$ that a dummy computation suggests the *true displacement*, the XOR of the two full assignments. Conditioning a parity on the [single suggested direction](finding-the-bit-that-exchanges-two-hidden-words.md) gives excess $`p/2`$. On the family below, $B$ independent dummy computations give one ordinary parity with excess at least
```math
                \frac{1}{512}\frac{p}{\sqrt{p+1/B}} .
```
Thus for $`Bp\ge1`$ this gives order at least $`\sqrt p`$, even when many of the suggested directions are false. The law of the output parity helps **every** difference in the sample at once. There is no penalty on an unlisted difference of the same form.

Here is the scope on a single layout, indexed only by length. Use $`m=2^k`$ source bits, and let $r$ be the rank of the affine address map's linear part on those bits, *ignoring their clauses*. All positions and gates count. Fix any positive rational $c$.

* For $`r\le\lfloor ck\rfloor`$, a uniform program on the numbered clauses and arity attains excess $`\Omega(2^{-r/2})`$ on every promised input. It can use the same budget for all those ranks. It need not be told the rank.
* At **exactly** $`r=\lfloor ck\rfloor`$, excess $`\omega(k^2\,2^{-r/2})`$ on every such print, even allowing the original arbitrary fixed constant of nonlinear addresses, would imply $`\mathrm{NP}=\mathrm{RP}`$. The comparison prices the exponent in the source arity. It leaves logarithmic slack.
* For the same grammar at full address rank $`r=\Theta(k^2)`$, **any** inverse polynomial excess on every promised input would already imply the same search result. This remains true even with the layout disclosed.

The first part is a constructive positive answer on a restriction. The others are implications only. There is no assertion that the gains above the displayed range are impossible. The complexity premise is important even though the public inputs in the comparison all have two solutions.

## Which candidate directions admit the gain?

Let $`V(x)`$ be the upper triangle, including diagonal, of $`xx^\top`$ for a binary vector $x$ of length $d$. Call $`D_{xy}=V(x)+V(y)`$ the chord of distinct vectors $`x,y`$. It identifies its unordered endpoints. Indeed the diagonal of the symmetric extension gives $`z=x+y\ne0`$. Pick a one there. At its index exactly one endpoint has a one, and the corresponding matrix row gives that entire endpoint. XOR with $z$ for the other. Check the result before using a proposed chord.

For uniform parity mask $a$ on these physical cells put
```math
                   X_{xy}=(-1)^{a\cdot D_{xy}} .
```
Distinct chords are orthogonal. A product of three has mean zero except on the three edges of a triangle. To see this, take the endpoints occurring an odd number of times. There are evenly many, at most six. If nonempty and their images summed to zero, their indicator would be orthogonal to the evaluations of all binary polynomials of degree at most two, including the constant. This contradicts the distance eight of the dual of the second order Reed–Muller code for $`d\ge3`$. See [Abbe, Shpilka and Ye, Table I and the distance and duality proof](https://arxiv.org/pdf/2002.03317#page=6). At smaller dimensions all functions have degree at most two. The only remaining three-edge multigraph without loops with all degrees even is a triangle.

For comparison, [Bollobás and Scott, Theorem 20](https://people.maths.ox.ac.uk/scott/Papers/maxcut.pdf#page=44) find an unrestricted cut with a surplus over half the total weight of a weighted graph. Here one needs a distribution of **physical parities** with a separate lower bound on every edge, including ones outside the observed list. The triangle restriction permits the following explicit construction.

## One parity distribution for all the edges

Count $B$ observations. Write $`n_{ij}`$ for the number of occurrences of unordered chord $`ij`$, discarding nonchords and zeros but keeping $B$ as denominator. Vertices are endpoint vectors. Let $`d_i=\sum_j n_{ij}`$. Take $q$ the least power of two with $`q^2\ge2B`$. On the vertices incident to any observations put
```math
 A_{ij}=\frac{\lfloor\sqrt{n_{ij}}\rfloor}{q},\qquad
 u_i=\frac{\lceil\sqrt{d_i}\rceil}{q},\qquad
 B_{ij}=\frac{A_{ij}+u_i u_j}{16}\quad (i\ne j) .
```
Set the matrix diagonals to zero, and extend everything by zero on other vertices. Include **all** pairs of observed vertices, including those with count zero. This is at most quadratic in the number of observations.

The squared norm of row $i$ of $A$ is at most $`u_i^2`$. Also $`\|u\|_2\le2`$ and the Frobenius norm of $A$ is at most one. Thus row $i$ of the second matrix has norm at most $`3u_i/16`$ and its Frobenius norm is at most $`5/16`$. Cauchy–Schwarz gives
```math
 \sum_j B_{ij}B_{lj}\le(9/256)u_i u_l,\qquad
 B_{il}-\sum_j B_{ij}B_{lj}\ge A_{il}/16\quad(i\ne l).
```

Give mask $a$ density proportional to
```math
           W(a)=\left(1-\sum_{i\lt j}B_{ij}X_{ij}\right)^2 .
```
Here the order can be any order of the vertices. Its uniform mean $`Z=1+\sum_{i\lt j}B_{ij}^2`$ is between one and two. By the triangle calculation,
```math
            \mathbb E_a X_{il} W(a)
             =-2B_{il}+2\sum_j B_{ij}B_{lj}\le -A_{il}/8 .
```
This gives the asserted neutral behavior even on unlisted chords. It is essential to restrict the possible target. For example in dimension three take just the two edges from zero to the first unit vector and from the second to the third unit vector. The sum of their chords is **not** a chord. The density gives this sum positive sign mean, which decreases separation below half.

### Bounded sampling on the actual positions

The [sampler](../experiments/square_root_gain_from_the_dummy_public_differences.py) multiplies the linear expression being squared by $`16q^2`$, and expands the square in binary characters by pairwise XOR of frequencies. There are polynomially many entries. Let $z$ be the resulting integer constant coefficient. With $`l=d(d+1)/2`$, the integer total weight is $`2^l z`$. Draw $`l+\lceil\log_2 z\rceil`$ bits as one integer. If it exceeds or equals the total, return a fresh fair parity. Otherwise locate the corresponding mask by successive prefix counts. At each prefix, summing out the unassigned bits removes exactly the characters that use them. Add the signed coefficients left and multiply by the number of suffixes. This uses integers of polynomial bit length and a polynomial worst-case clock, including degenerate samples.

The accepted fraction is at least half. Conditional on the observed counts, separation excess on chord $`il`$ is therefore at least
```math
       \frac{A_{il}}{32Z}\ge \frac{1}{512}\sqrt{n_{il}/B}.
```
Use $`\lfloor\sqrt t\rfloor\ge\sqrt t/2`$ on positive integers and $`q^2\lt8B`$. For the true chord let $`P=n_{il}/B`$ on independent samples. Then $`\mathbb E P=p`$, $`\mathbb E P^2\le p(p+1/B)`$. Hölder gives
```math
       p\le(\mathbb E\sqrt P)^{2/3}(\mathbb E P^2)^{1/3}.
```
This proves the opening bound. The square root for an unweighted list cannot generally be improved using only the list. For all pairs of $v$ different vectors any cut divides at most $`v^2/4`$ pairs. Its average excess is at most $`1/(2(v-1))`$, of order the inverse square root of the list length. This is an information comparison for the list, separate from the implication for a solver reading the clauses.

## Obtaining the list from the formula alone

Use [the protected walk](how-to-hide-one-walk-step-on-the-actual-public-positions.md#one-unseen-row). The scale below is fixed once for all choices of the advantage, the rank parameter and the constant number of observed addresses. Take powers of two $`m=2^k`$, $`k\ge2`$. Use any proper unique-source input on $m$ names. There are no duplicate source clauses. Set
```math
     d=a=2^{\lceil\log_2(k^2)\rceil},\qquad
     \ell=T=2k,\qquad K=2k^5 .
```
Here $d$ is the side, $a$ the number of bits in the address and $K$ the number of coefficients per polynomial in the field of size $`2^a`$. Use the fixed public [binary tower](../experiments/one_activation_body_for_all_hashes_and_parity_masks.py) for multiplication. Take $`\log_2 d+2`$ early rows per address bit, and $`2(\log_2 d+1)+1`$ shares in each protected AND. Thus these resources tend to infinity and cover every fixed correction size for large $m$. Use [Schedule](../experiments/one_public_walk_for_all_constant_correction_sizes.py) with all limits equal to the alphabet size to enable all $T$ flips. It costs only comparisons on $`a+1`$ bits. There is no table of all field elements. These selector gates could also be pinned.

The number of printed names is $`m\,(\log m)^{O(1)}`$, with possibly a large exponent and constants. The early prefixes cost $`O(ma\log d)`$. There are polynomially many in $k$ other names before copies, including all pair tests. The description length $L$ is polynomial in $m$, counting even $`O(m^3)`$ source clauses. For this claim use canonical variable order, with the source positions first. The clause and literal order is immaterial. The source width is recoverable from total arity. The [arity calculation](../experiments/square_root_gain_from_the_dummy_public_differences.py) counts the full layout without allocating it. It is strictly increasing in $k$. The prefix cost strictly increases, the counts of all other gates are nondecreasing, and each doubling of the tower degree retains the former multiplication table on the old basis. Thus testing successive powers through the supplied arity suffices. No recognition guarantee is needed off promise. Added XOR paths are **absent**.

For each dummy probe, discard just the clauses entirely within the first $m$ names. Pin those names to a fresh uniform string. Perform unit propagation. Try both bits at the first remaining unsettled name and propagate. Return the XOR of the two assignments when both are complete and valid for the retained clauses. Use zero on failure. This [procedure](../experiments/pinning_an_unsatisfied_prefix_before_choosing_the_public_parity.py) never checks the deleted clauses.

Indeed the remaining proper clauses include **all** gate definitions. All padding names used to extend short clauses are already set. Every deterministic gate is fixed by its inputs, and its defining rows propagate the correct output. Thus the two latent vectors and all their common intermediates are computed. At a cell with zero difference the inactive test propagates its bit. If the vectors agree, the computation ends with only one assignment. Otherwise the remaining unsettled names are the changing cells. Both candidates solve all retained rows, and every pair of changing cells has its relative parity enforced by a pair of activated clauses. Fixing one therefore settles all of them. No failure of the private source conditions affects this step.

The two formal candidates differ exactly on a chord, located by the [cell incidences](a-parity-without-a-known-base-word-on-a-symmetric-array.md). The rank-two promise on the real address assures a true nonzero chord. An arbitrary uniform dummy string gives that same address with probability $`2^{-r}`$, possibly giving the same chord on other addresses too. Consequently $`p\ge2^{-r}`$. The first assertion follows with $`B=2^{\lfloor ck\rfloor}`$. If only one trial is affordable, conditioning on its direction already gives excess $`2^{-r-1}`$. Thus fixing a logarithmic address bound before specifying the desired inverse polynomial can make the original task easy on these inputs.

## Why a stronger uniform guarantee would find the source

Here is the converse calculation. The cost of simulating the address, the number of possible selected cuts and the probability of a rank exception all matter. Keep the entire layout above, without changing a gate count.

Fix an arbitrary constant $h$ of nonlinear positions. Work from a unique private source on at most $`m/2`$ variables, pinning remaining source names to zero. Such pins cost four proper clauses each. Put $`b=\lfloor ck\rfloor`$. Give the first $b$ address bits independent uniform affine answers on the first $`m/2`$ positions, XORing the indicated number of independent uniform rows per bit. The loss in rank among the first $b$ is at most $`2^{b-m/2}`$ by summing over nonempty combinations. To require total rank $b$ use effective zero rows for the remaining address bits. To require **full** rank $a$ use distinct unit rows on pinned source coordinates. In either case these latter bits always evaluate to zero at the source. A bounded rank promise on the printed row matrix need not describe the entropy of the real word.

Draw the field coefficients independently uniformly. At a fixed address $v$ is uniform and $w$ its translate by the independent walk of length $`2k`$. The probability of losing the rank-two condition is at most
```math
                  2^{1-d}+(2k/d)^k=m^{-\omega(1)}
```
by the [return calculation](how-much-of-the-public-diagonal-must-one-xor-read.md#the-hard-inputs-for-the-reverse-implication). The solver is clocked even on failed promises.

### Uniform synthetic comparison

For any selected set of at most $h$ nonlinear positions reserve one untouched early row per active bit. In scoring the very same cut substitute independent uniform bits for the reserved answers, then recompute downstream gates. The new address is uniform on the $`N=2^b`$ points with zero suffix even on a fixed print. The affine part on all common names cancels. Use the [share simulation](how-to-hide-one-walk-step-on-the-actual-public-positions.md#coefficients-and-averages), allowing every coefficient gate to be observed. This time all varying correction positions are individual cells. At most $`4h`$ local vertices are touched in the common part and at most $`2h`$ more in the varying part.

For clarity, at a fixed frequency outside those varying vertices let $x$ be the least possible absolute single-step eigenvalue as their frequencies vary, as in the [walk estimate](how-much-of-the-public-diagonal-must-one-xor-read.md#the-synthetic-sign-bound-with-both-observed-wires). The maximum is at most $`y=x+O_h(1/d)`$. The probability per step of hitting the common vertices is $`u=O_h(1/d)`$. Per unit of the grouped Fourier energy, averaged over the frozen latent letters, the sign contribution is at least
```math
                    (1-u)^{2k}x^{2k}-2ku(y+u)^{2k-1}.
```
For $`x\ge\xi`$ with any fixed positive $`\xi`$, the negative term divided by $`x^{2k}`$ is at most $`O_h(k/(d\xi))\exp(O_h(k/(d\xi)))`$, tending to zero. For $`x\lt\xi`$ the whole negative charge is at most $`2ku(2\xi)^{2k-1}`$ for large $m$. Take $`\xi`$ so small that this is $`o(N^{-1/2})`$. Energies sum to one. If there is no mixed observation, even powers alone give nonnegative sign.

There are $`2^{O_h(k^4)}`$ possible descriptions for this bound. The dense pullback on the array takes $`d(d+1)/2`$ bits, the correction positions $`O_h(\log L)`$ and the truth table a constant. The count pays for **all tapes and all selections after inspection**. Freeze and center as in the two comparisons of the share proof. Each average has terms of absolute value at most two, independent through $K$ addresses by interpolation. In the first comparison this holds after freezing the entire polynomials of inspected intermediate values. In the second, only the final letters at the common vertices matter.

Use moment order $`j=2k^4\le K`$. Its expansion for centered terms equals that for independent copies of the terms. Subtract a second independent set by convexity to upper bound this moment. The differences are symmetric and bounded by four. In the expansion only sequences of indices with even multiplicities contribute. Choose a pairing and an index for each pair, at most $`j^{j/2}N^{j/2}`$ choices. Thus the probability that a centered average exceeds $`\tau`$ in absolute value is at most
```math
                  \left(\frac{4\sqrt j}{\tau\sqrt N}\right)^j .
```
Set $`\tau=C_h k^2/\sqrt N`$. A sufficiently large fixed $`C_h`$ pays for both comparisons and the full menu, leaving failure probability $`\exp(-\Omega(k^4))`$. Therefore synthetic separation probability, even with the real formula given before selection, is at most $`1/2+O_h(k^2/\sqrt N)`$.

### Search and the two ranks

A guarantee as in the second assertion leaves an inverse polynomial gap between real and synthetic scores after both rank losses. Invoke the [one-row reduction](when-two-local-bits-can-use-a-printed-parity-of-the-whole-block.md#acquiring-the-private-word-from-the-gap). The following costs use only the active rows.

1. Partition by the physical correction positions in the fixed layout. There are at most $`(1+L)^h`$ sets. Do not condition on the selection event. Give both indicators value zero for mismatches.
2. Change the reserved answers one by one. Some set and step have inverse polynomial signed gap. Freeze all rows but this one, the printed coefficient tables and preceding dummy bits. An inverse polynomial fraction of freezes retain at least half the gap.
3. Guess the address with the challenged answer removed, and at most $h$ early readings from the other private positions. This takes at most $`2^{b+h}`$ trials. **There is no guess of the full field element.** The high suffix at the source is already specified. The reserved chain and its copies are disjoint from the observation, so the correct guesses remain the same for every challenge row.
4. Recompile on each queried row. Score both pairs at the two possible addresses with that call's cut. Late computations use the guessed address and the known polynomials only. Common early parity terms cancel. The difference of the two separation indicators divided by two predicts the row parity on the unknown first half of the source with the signed gap. Use fresh random coins to round this bounded value to a sign of the same mean. [Goldreich and Levin, Lemmas 1 and 4](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=4) give a polynomial list. Verify all candidates and repeat the freezes a polynomial number of times as in the linked reduction.

Apply [Valiant and Vazirani isolation](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=4) with unique gate extensions before this construction. Pad after counting these names. Check actual source satisfaction in all cases. This yields a polynomial worst-case clock and no false positive. For the full-rank assertion, an alleged excess $`L^{-\nu}`$ is at least $`m^{-g}`$ for some fixed $g$, since the layout is fixed. Take a constant $`c\gt2g`$ in the **choice of coefficient distribution only**. Use the unit-row suffix on the pinned coordinates. Both the synthetic error and the exceptional probabilities are then negligible compared with that excess. The number of guesses remains polynomial. The original [signed BIAS transfer](two-public-words-with-a-local-correction-to-the-cut.md) would follow from verified search under this hypothesis.

## Checks on the actual clauses

The controls are deliberately reduced instances. Even the first growing arity below uses far more positions. All the following checks passed in signed archives of `6bea198b0` for propagation and `8886a1543` for the sampler and Lean.

* On the same 76,206 names and 319,437 clauses, changing just the early rows to give ranks zero through four yielded respectively 16, 8, 4, 2 and 1 exact recoveries of the true displacement from all 16 possible dummy strings. At full rank three strings gave zero difference. The reader was given the prefix width four on these reduced controls. It used only unit propagation on retained signed clauses. Each proposed direction agreed with independent direct gate evaluation. The [duration circuit](../experiments/pinning_an_unsatisfied_prefix_before_choosing_the_public_parity.py) also passed eight boundary values using 257-bit comparisons with 28,310 proper clauses and no lookup table.
* The square sampler found twelve distinct nonzero chords in the last control. With those exact counts the true direction had excess $`3023/524288`$ and every listed direction had at least $`317/65536`$. For this small sample the old one-direction gain $`1/32`$ on the true direction is larger. On the 496 equally weighted edges of the complete 32-vertex test, the new minimum was $`30481/16777216\gt1/992`$. The improvement is an asymptotic guarantee. Either method can have the better finite constant.
* The [integer checks](../experiments/square_root_gain_from_the_dummy_public_differences.py) covered 4,494 multisets of size at most three on three-bit vertices, all 125,832 triangle comparisons, 32 random weighted lists, four complete graphs and the failed nonchord control. On the physical mask space and the smaller complete tests both ends of each nonempty integer sampling interval gave the correct parity. The arity formula agreed with the 76,206-position print. For the growing parameters it gave 1,909,322 positions at $`m=4`$ and 16,826,630,506 at $`m=8`$. Those growing prints were counted only.
* [ChoosingEveryChordByOneParity](../lean/ChoosingEveryChordByOneParity.lean) proves the cross bound, rounded row bound and the final pointwise charge in `cross`, `row` and `charge`. Lean 4.19 at trust zero used only `propext`, `Classical.choice` and `Quot.sound`. The Reed–Muller application, sampling law, synthetic estimate and search implication are handwritten.

```sh
python3 -B experiments/pinning_an_unsatisfied_prefix_before_choosing_the_public_parity.py
python3 -B experiments/square_root_gain_from_the_dummy_public_differences.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/ChoosingEveryChordByOneParity.lean
```

The weighted cut and coding results above are prior ingredients or comparisons. I leave novelty open. The unresolved operation is still a single uniform corrected cut with inverse polynomial excess on **all** proper two-word formulas. Even here the proved guarantee from dummy sampling falls below inverse polynomial when the true chord is superpolynomially rare. Obtaining inverse polynomial excess at full address rank would suffice on its own. No full-rank chooser of that quality or proof of impossibility is claimed.
