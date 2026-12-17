# A growing number of printed checks in a certificate for the real pair

December 17, 2026. BIAS, family 947, r1876. Working proof and handback.

The [exact threshold of half the checks](half-the-vertex-checks-suffice-to-certify-the-real-pair.md) at `c19cdfd60` extends to a growing number of vertices. The change is to count edges after deleting the inspected vertices and to choose the outside reference vertex **after** seeing all the close masks. This lets the number of whole printed parity chains inspected in a term grow nearly logarithmically, with exponential costs in a power of the old length.

## Parameters and conclusion

Use the same [genuine signed input](an-exponential-price-for-the-selected-positions-in-a-real-pair.md#printed-inputs-and-test-columns) at $`c=1`$ and fixed correction bound $h$, with $`m=2^k`$ and $`n=\lfloor 2^k/k^3\rfloor`$ old positions. Take any even $`p\ge 4(2h+2)+8`$ and put
```math
 \ell=2^{2h+3},\quad M=\binom p2,\quad
 \lambda=\lceil\log_2(2\ell p)\rceil,\quad a=128\ell p\lambda,\quad B=2^a .
```
Use the largest multiple $L$ of $`\ell`$ with $`(B+2)ML\le n/8`$. Set
```math
    N=ML,\qquad d=pL/\ell,\qquad H=N/d=\ell(p-1)/2,\quad t=p/2-1 .
```
Here $d$ measures the number of logical edge bits that a mask may miss. The number of parallel edges per pair is now $L$, independently of the old convention for $d$. We take $p$ growing with $k$ and $`a\le(1-\eta)k`$ for some fixed $`\eta\gt0`$. In particular $L$ is exponentially large in $k$ and $`N=\Theta(n/B)`$.

For each retained genuine answer, use [identity (1) at the half threshold](half-the-vertex-checks-suffice-to-certify-the-real-pair.md#costs-on-the-printed-table). Each signed term can inspect all the selected inputs and every printed XOR prefix on $t$ vertices including the vertex being charged. Each positive term can likewise inspect any $t$ vertices. Sets can vary by row and term. Allow arbitrary real functions with the stated costs of $`2^N`$ common columns per violation and total positive matrix size $`2^N`$. Then at most a $`2^{-\Omega(N)}`$ fraction of all placements can jointly certify
```math
                   \beta_\sigma\gt\tfrac12+C_h\sqrt{k}/m+2^{-N}.
```
This concerns a cut law on the actual pair, even allowing a choice knowing the pair. The same fraction bound holds for certifying an absolute [matched signed gap](an-exponential-price-for-the-selected-positions-in-a-real-pair.md#matched-excess-and-simultaneous-feasibility) above $`2^{-NB/8}`$. Allowing $`t+1`$ vertices on **either** side in the first test again permits a certificate with perfect separation on the entire table, by the two [half payments](half-the-vertex-checks-suffice-to-certify-the-real-pair.md#what-changes-at-exactly-half).

For any fixed $`0\lt\delta\lt1`$, taking $p$ a sufficiently small positive constant depending on $`\delta,h`$ times $`k/\log_2 k`$, rounded down to an even integer, gives $`a\le\delta k/2`$ at large $k$, so $`N\ge n^{1-\delta}`$. Taking $p$ of order $`k/(\log_2 k)^2`$ gives $`N=n^{1-o(1)}`$. These are asymptotic claims.

## Neither the slot budget nor the rank estimate needs a fixed graph

Here is a check of each change to the estimates in `c19cdfd60`. Continue to use all shores $U$ with $`|U|\le t`$. Delete the $`|J|\le t`$ inspected vertices. If $U$ is not contained in $J$, its cut restricted to the remaining vertices is nonempty, since $`2t\lt p`$. The two remaining sides have sizes $`i,j\ge1`$ with $`i+j\ge p/2+1`$. The number of crossing edges outside the inspected stars is
```math
                        ijL\ge (i+j-1)L\ge pL/2\gt d .
```
This proves the small shore toggle property used in (4) of [the original table argument](an-exponential-price-for-the-selected-positions-in-a-real-pair.md#testing-all-local-stars). It also gives the same inequality for the cut terms in every conditional matrix test. Counting only one bundle here would be too expensive.

The dimension and error estimates are as follows.

1. There are at most $`2^p=2^{o(N)}`$ choices of the vertex set. Collecting terms over them and erasing locally incorrect values as before still leaves at most $`2^{3N}`$ common functions in the signed calculation. The projection dimension ratio is at most $`2^{4N}B^{-d}`$. Since $`a/H\ge256\lambda`$, the exceptions for norm loss exceeding $`B^{-d/4}`$ are at most $`2^{4N}B^{-d/2}\le 2^{-100N}`$.
2. The [Hölder estimate](half-the-vertex-checks-suffice-to-certify-the-real-pair.md#controlling-the-projection-against-a-tall-column) now costs
```math
                    2^p a^{N/2} B^{-d/4} B^{N/a}\le2^{-10N}.
```
Indeed the binary logarithm divided by $N$ is $`p/N+(\log_2 a)/2-a/(4H)+1`$, and $`\log_2 a\le 7+2\lambda`$.
3. For the [column trace calculation](half-the-vertex-checks-suffice-to-certify-the-real-pair.md#normalizing-one-set-of-inspected-stars-at-a-time) the remaining level $j$ is at least $`pL/2`$. Thus $`Na/j\le (p-1)a`$. The bound in (6) there becomes
```math
                2^{4N}(4pa/B)^j
                      \le 2^{4N}B^{-d/2}\le2^{-100N}.
```
The loss for a union over $x$ and the two vertex subsets is at most $`2^{N+2p}`$. As before average the exceptions over the exposed slot choices, then bound the total mean of the row traces by $`2^{p+3N}`$. Errors such as $`2^p2^{-12N}`$ times eight times this mean remain $`o(2^{-N})`$.
4. The matched calculation deletes at most the fraction $`B^N2^{26k-NB/2}`$ of columns. Its residual times the density bound costs at most $`2^{1-NB/8}2^p B^{N/2}`$. Both are $`2^{-\Omega(n)}`$, since $`a/B=o(1)`$ and $`NB=\Theta(n)`$. The smaller residual in the exact feasibility argument is also harmless.

## One exterior vertex for every close tap combination

Keep the [early character decomposition (6)](an-exponential-price-for-the-selected-positions-in-a-real-pair.md#what-the-early-wires-can-expose) at a fixed support. At most $`2h`$ stars belong to the set $J$ of directly inspected helpers or partially inspected blocks. A nonzero full combination on another star still has rank $`D-1`$ for $`D=(p-1)L`$. We have $`d\le D/4`$. The union of its small-distance exceptions over the $`2^p`$ shores and polynomially many masks costs $`2^{-\Omega(N/p)}`$, since $`D=2N/p`$ and $`p+k=o(D)`$. This is the cost for choosing good **printer data**. Once those data are fixed, we count exceptional **placements** at the stronger rate stated above. In particular a raw-data exception at the first rate is not added to a statement at the second rate.

Every close combination has a unique nearest shore and it lies inside $J$, by the restricted cut count. Mark the edges where the combination differs from this cut. Over at most $`2^{2h}`$ combinations the number of marked incidences, counted even twice per edge, is at most
```math
                    2\cdot 2^{2h}d=pL/4 .
```
There are more than $`p/2`$ possible exterior vertices. Some one of them has fewer than $L$ marked incidences. In every bundle from it to $J$ take one unmarked edge. The choices apply simultaneously to all close combinations. This proves the required linear choice of correcting shores by the [same representative argument](an-exponential-price-for-the-selected-positions-in-a-real-pair.md#correcting-every-subset-of-one-support-at-the-same-time). Each far term still has mean square at most $`4B^{-d}`$, enough at threshold $`2^{-8N}`$ even summed over $`2^p`$ shores and polynomially many masks. There are still only constantly many sign patterns of the fixed number of early taps in the simultaneous late choice. Thus the constant $`C_h`$ does not grow with $p$. This verifies the remaining estimate in the contradiction.

[AnOutsideVertexForAllCloseMasks.lean](../lean/AnOutsideVertexForAllCloseMasks.lean) at `c9ea5b7ff` checks the two counts, with [KeepingOneLineAcrossTheTaps.lean](../lean/KeepingOneLineAcrossTheTaps.lean) for the simultaneous signs and [PayingWithHalfTheParityChecks.lean](../lean/PayingWithHalfTheParityChecks.lean) for the exact escape at half. All three were replayed in Lean 4.19, trust zero, with standard axioms or none. The asymptotic analysis and transfer to the generator are on paper.

## Decision on the signed score

The [opening test of measured signs](what-the-old-clauses-still-allow-at-every-measured-address.md) lacked the independently noisy right sides in Basu, Lin and Manohar, Theorem 3.1. Subsequent tests allow [common positive and integer moments](what-the-positive-and-integer-address-tables-can-imply-together.md), [adaptive questions](which-adaptive-questions-survive-all-pruning-at-a-proposed-address.md), [determinants](changing-the-address-without-changing-the-rank-of-the-full-moment-test.md) and [arbitrary precision common real factors](real-column-factors-at-arbitrary-precision-on-the-genuine-address.md) in their respective scopes. The direct identity now has an exact local threshold on the printed family. The [earlier full-table estimate](one-correction-for-every-common-semidefinite-test-at-a-wrong-address.md#a-correction-lemma) granted the one-bit noise comparison and rejected the proposed repetition estimate. The threshold here uses no smoothing or flip-rate premise.

**The unrestricted BIAS claim is unchanged.** The obstruction is to certifying the true advantage by prescribed clause charges and common positive columns. At half the checks one may already certify a perfect cut selected knowing the pair. A direct full search can also avoid these certificates, and checking the original vertex parities is particularly easy on the exposed branch. No inference from a uniform reader to a certificate below the threshold has been proved. An implication of that kind, or an argument covering operations on the clauses outside this representation, is still required to draw an unrestricted lower bound. The measured signed gap on arbitrary old inputs remains open.

## Replay boundary

I checked the signatures and live ancestry of the 93 checkpoints through `dc9a3c9fe` against `cc08e0783`. The 44 Lean files and 11 Python files introduced in this investigation matched their clean replay sources. Lean 4.19 at `-t0` with warnings treated as errors gave 154 declaration checks. One needed no axioms, and the others used subsets of `propext`, `Classical.choice` and `Quot.sound`. All 11 Python replays reproduced their earlier outputs byte for byte. The three full print controls used `--full` on the [original graph](../experiments/checking_the_old_clauses_under_every_proposed_power_address.py), the [cube substitutions](../experiments/checking_signed_cube_substitutions_in_the_old_measurements.py) and the [quadratic consequences](../experiments/testing_all_quadratic_consequences_at_the_wrong_power_address.py).

The first control includes a correction at `19f8ba512`. In the tag assertion a negative operand indexed the extended mask list from the end. The corrected test uses the absolute operand index and exercises both input positions with a nonconstant mask. The earlier paired and independent outputs on 5,118,666 clauses were unchanged. Those controls use reduced parameters and check earlier transfers. They do not instantiate the asymptotically large bundles in this proof.
