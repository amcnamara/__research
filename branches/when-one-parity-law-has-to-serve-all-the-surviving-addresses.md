# When one parity law has to serve all the surviving addresses

December 16, 2026. BIAS, family 947, r1871.

For fixed $`c\gt0`$ rational and fixed correction size $h$, the [attainable scale](one-public-parity-law-with-equal-gain-at-every-legal-address.md) has an **unconditional** interpretation on a single print. Use the [same family](a-prescribed-public-advantage-without-a-known-word-or-address.md) and tests, with $`m=2^k`$.

Give an algorithm the entire signed formula. It must fix one distribution on cuts. Each cut is a parity of arbitrary positions plus any Boolean function of at most $h$ positions, possibly different from cut to cut. Take the worst separation probability on the following **formal** pairs. Fix the old unique word. Set the source guard to one, the private variables to zero, and the private auxiliaries according to their definitions. For every field element $z$ and every free suffix $y$, use the unique markers producing $`(z,y)`$ from the actual early measurements. Evaluate all gates and both readings, dropping any pair without full distance or with a zero endpoint. These readings satisfy every [affine and quadratic line through the stated proof degree](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md#keeping-every-address-after-affine-and-quadratic-filtering). The active private contradiction still violates original clauses.

**Claim.** For each sufficiently large $k$ there are signed prints with two genuine words where the optimum worst separation on those formal pairs is
```math
                      \frac12+\Theta_{c,h}\left(\sqrt{k}\,m^{-c}\right).
```
The upper bound allows unbounded computation to select the distribution. The bounded chooser attains the lower order with no correction. The same result holds on adding the genuine pair to the test set. We do **not** infer any upper bound for the genuine pair by itself. With unbounded time that pair can be recovered and separated with certainty.

## One fixed law of addresses

The [price argument](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md) uses a synthetic hybrid with replaced answers, specific to the requested support. That sampling step does not by itself give a hard distribution of formal inputs. Instead, draw the print as before, and use the uniform distribution on
```math
                  (z,y)\in F\times\mathbb F_2^f
```
with the guard and genuine chains just specified. This is one common distribution, **before** selecting any observation. Denote by $E$ the event that all full hit labels are distinct. For a cut $R$ and the two full readings $A$ and $B$, consider
```math
      S(R)=\mathbb E_{z,y}{\bf1}_E\,(-1)^{R(A)+R(B)}.
```
As in the earlier comparison, evaluate the array at zero as well for this intermediate step.

For a fixed good core and fixed early measurements, with probability $`1-O_{c,h}(m^{-c-3})`$ over the late choices,
```math
                        S(R)\ge-O_{c,h}(\sqrt k\,m^{-c})
```
for **all** such $R$. Here are the details of the substitution in that argument.

1. Every early bit at a given $`(z,y)`$ is determined before the late choices. This includes marker values, raw prefixes, literal copies, the old word, the odd powers, the guard and all private positions. No early chain needs to be reserved and no answer is guessed. The exterior reading does not change between the two array settings. In particular the support may include the guard.
2. For each support use [the same reservation of uninspected late shares](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels). Early values at a given point, just like the frozen data taken by that support, can appear in the conditional sign of the table. This sign sees outside low positions only through the ordered visible hits. The high list retains its original law. At each $z$ there are now $`2^f`$ distinct field addresses instead of $`2^l`$. Since $`f\ge l`$, the moment at order $`2k^4`$ still gives the required concentration with tolerance $`k^6 2^{-l/2}`$. The same argument applies to the visible initial frequencies. The count of cuts for this first uniform approximation is at most $`2^{O_h(k^4)}`$, since the ordinary parity cancels on the common gates. No claim is made about arbitrary functions replacing that parity in the first approximation.
3. The remaining coefficients factor by [ordered visible and ordinary groups](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#factorization-and-finite-differences) with a bounded kernel common to every ordinary minority profile. It averages over the new suffix range but still has no dependence on the sampled matrix. The finite-difference estimate is uniform in that kernel for each fixed freeze. Integrating its failure probability and taking the same union proves the simultaneous scalar bounds. The contraction, ideal energy comparison and error sums are unchanged.

To normalize, let $p$ be the fraction of addresses satisfying $E$. The mean of $p$ is $`p_*=(d)_r/d^r=\Omega(1)`$. Indicators from different $z$ have zero covariance by two-point independence of both the high and low lists. Even treating a whole fibre as one bounded variable gives variance at most $`1/N`$ with $`N=2^b`$. Thus $`p\ge p_*/2`$ except with probability $`O(1/N)`$. The expected fraction with $E$ but a zero endpoint is at most $`2^{1-d}`$. By Markov the loss is at most $`m^{-c-1}`$ except with probability $`m^{c+1}2^{1-d}`$. All failures together tend to zero, including the failures of the public tests and the span check. The actual pair has full distance and nonzero endpoints with probability bounded below by a positive constant. So we may fix one print with every required property.

Delete the zero-endpoint terms and divide by the surviving fraction, which is bounded below. The conditional mean sign is still at least $`-O_{c,h}(\sqrt k\,m^{-c})`$. This is one distribution on formal addresses **of the fixed print** giving the bound against every deterministic cut. By averaging, any mixture of cuts has some usable pair attaining at most the claimed upper probability. The [bounded chooser](one-public-parity-law-with-equal-gain-at-every-legal-address.md#the-check-on-the-weights) gives the lower side on all these pairs and the actual one. This finishes the comparison.

## The missing step on the true words

For one explicit comparison of proof obligations, fix $`c=1`$, and even take $`h=0`$. On these signed prints a plain parity of the diagonal already has the small-constant guarantee. Requiring a large enough constant **only on the two actual satisfying words**, at that same order $`\sqrt{k}/m`$, suffices for [verified randomized SAT search](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair). That proof does not tell the reader which address is genuine. Increasing the constant on every preceding formal address is impossible, even for mixtures with a fixed number of correction bits, once the constant exceeds the corresponding bound proved here. Thus a proof by simultaneous success on all surviving readings cannot meet the sufficient target. The true-word reduction and this obstruction use different distributions, and a large enough constant can be taken to exceed both bounds.

At the level of existence of algorithms this restricted target is equivalent to the classical [signed BIAS objective](../OBLIGATIONS.md#scope-checks), granting the reviewed [aggregate extraction implication](one-witness-from-the-average-over-forced-histories.md#recovering-from-aggregate-correlation). In one direction, verified SAT search on the two activated trials at bounded cost answers every forced sign with high constant probability. Check each candidate before using it and give a fair bit on failure. This is stronger than the required average with conditional cost. In the other direction, BIAS with its public history law gives verified randomized search by the cited implication. Find a first word of the two-word print and search for a word with one of its bits reversed, trying all positions by pinning. These are ordinary SAT calls with polynomial padding and bounded repetition for verification. When two distinct words are recovered, choose a coordinate of disagreement. Decline to a uniform parity on failure. The resulting uniform algorithm beats any fixed constant times $`\sqrt k/m`$ in excess over half on sufficiently large members. Neither implication supplies the missing algorithm.

No claim here excludes computation on the original clauses, diagonal or off-diagonal, to detect the real address. In particular the false private setting is identifiable if a fully proposed word is supplied. Verifying a word and choosing a parity before seeing either word are different operations.

## A finite check against extrapolation

The [eight-change control](one-public-parity-law-with-equal-gain-at-every-legal-address.md#a-signed-circuit-where-the-correction-changes-the-answer) is deliberately small. It does not obey the asymptotic size estimates. We can independently solve the simultaneous **diagonal-only** game there.

In the signed loop order the eight masks of changed positions are
```math
                    120,\ 135,\ 142,\ 163,\ 184,\ 201,\ 202,\ 204.
```
The first, second, third, fifth and sixth XOR to zero. Any diagonal parity misses at least one of those five, since five hits would have odd parity. Conversely the five diagonal masks
```math
                             127,\ 56,\ 39,\ 111,\ 9
```
miss precisely one each of those five in the displayed order, hitting every other change. The optimum minimum rate is therefore $`4/5`$. This already exceeds the equal rate delivered by calibration on this finite example.

One corrected cut has rate one here. Number bits from zero in the recovered order. The eight vectors $v$ all satisfy
```math
                             v_3+v_0v_1=1.
```
Use ordinary parity on loop three and add the product of loop one with the common **signed change literal** for loop zero. On the pair the latter literal has value $`v_0`$ in both readings. Thus the product changes by $`v_0v_1`$. It is essential to use the actual orientation of the control, and no orientation of either varying loop is needed.

The [signed comparison](../experiments/distinguishing_diagonal_masks_from_a_correction_on_the_eight_signed_changes.py), `d2608d382`, reads the list and literal signs from the formula before consulting the construction. It checks all 256 diagonal masks. The two correction arguments on that shuffle are the zero-based positions 279791 and 347639. The test checks the cut on the verified pair and on the directly evaluated array and change literals for all 32 chart settings. The latter check concerns the inputs to the cut, without assuming the private clauses hold at those settings.

On this same reduced print a parity of **all** array cells can also be perfect. The 32 differences of the full 36-coordinate array are distinct with binary rank 21. The augmented linear system demanding an odd reading on each is consistent, and the recovered mask scores perfectly on the genuine pair too. This last calculation uses the generator's list of array differences for diagnosis. It is not the input given to the two-position algorithm. One cannot use the diagonal optimum alone to certify a price for the ordinary full parity. In the asymptotic argument this is why the first concentration estimate pays for all array positions, followed by the contraction for the chosen parity.

```sh
python3 -B experiments/distinguishing_diagonal_masks_from_a_correction_on_the_eight_signed_changes.py
```
