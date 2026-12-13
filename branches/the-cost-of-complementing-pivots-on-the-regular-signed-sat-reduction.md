# How many pivots must agree in two passing numbered SAT words?

November 30, 2026. On the complete regular folded SAT reduction, two passing words with complementary exterior bits must keep a positive fraction of their physical pivot bits the same. On every nonfallback layout this fraction exceeds **4.342%** when the exterior is coherent on the true recovered types. With exponentially high probability over the signed socket matching it exceeds **4.14% simultaneously at every physical exterior**, including assignments that split each clone cloud differently. At the coherent honest exterior of any such YES layout, **4.343% plus three pivots suffice**. The same physical calculation, at the zero exterior of a finite received chart, gave the exact minimum of 38 common pivots out of 192 and costs 539/539 against the strict cutoff 540.

Here a coherent word assigns one bit per base exterior type and transports all received sign phases. The input consists of the original numbered signed clauses. The complete-source lower bounds hold for algorithms with arbitrary time and full access to the clauses. The positive count at the honest word is conditional on having that exterior. The finite decoder below also works at an exterior chosen directly from the input.

The earlier deterministic compact reduction used two smoothing stages and proved a lower bound of \(0.19763S\) on monochromatic ternaries for every word. The present reduction uses the complete rounded 15+15 tuples, full omission connectors, exact-degree positive and negative socket pools, the registered repairs and its own fixed fallback. The paid defect below permits an unpaired trim on the original supported signed row measure. The bounded-degree estimate uses the exact socket law. [Compact histogram and its finite envelope](choosing-an-opposed-literal-in-every-row-of-the-compact-sat-image.md) · [Original signed regular reduction](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md) · [Accepted branches and numbered layouts](retaining-pivot-pairs-in-the-sat-reduction-on-both-promises.md)

## Exact cost of agreeing at a pivot

There are \(P\) pivots, \(S=30P\) ordinary rows and an individual native cutoff \(T=45P/16\). Fix an exterior \(x\). At one pivot let \(a,b\) count equal signed exterior pairs in the two banks. Of these, \(i,j\) respectively are doubly false. With first exterior \(x\) and second exterior \(\bar x\), the best summed prices for opposite and common pivot bits are
\[
 O=\min(i+b-j,j+a-i),\qquad C=\min(a,b).
\]
Indeed the first pivot activates one bank and the second either activates the other or the same one. At \(\bar x\) the doubly false counts are \(a-i,b-j\). For \(k=a+b\) and \(d=|2(i-j)-a+b|\), the opposite price is \((k-d)/2\). Allowing the pivot bits to agree saves at most
\[
 G=(O-C)_+=\tfrac12(|a-b|-d)_+\le7.
\]
The numerator is even and \(|a-b|\le15\). Consequently any pair with \(h\) common pivots has summed native loss at least \(\sum O-7h\). The best summed price with at most \(h\) agreements subtracts the \(h\) greatest measured \(G\)'s from \(\sum O\). Filling the private path of each ordinary row separately attains its truth-table price, and any physical assignment incurs at least its ordinary price. [Both original native completions](local-degree-transfer-for-five-row-source-loss.md)

## Transfer through rounded tuples and actual signed sockets

Write \(\mu\) for the original signed folded row distribution conditional on distinct outer copies, including its old pivot name and sign. Its two signs have equal mass at each pivot. Simultaneously reversing both right signs preserves \(\mu\) and the two folded names. For every coherent old right assignment its unmarked pair product has absolute mean at most \(4\delta\) on either promise. This is the empty left Fourier coefficient in the published noise mixture. The bound uses the right function on actual conditioned clause labels, with no old satisfying assignment required. [Håstad, §6, Lemmas 6.7 and 6.13](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=38) · [Unmarked coefficient and simultaneous reversal](unequal-pivot-stars-from-the-folded-three-query-test.md)

Let \(q\) be the mass of colliding folded right names removed, \(\rho\) the total variation of rounding on the normalized proper law, \(\eta\) the relative ceiling distortion in tuple weights, and \(\kappa\) the final connector star fraction. Use \(q,\rho,\delta,\eta,\kappa\le e=2^{-25}\), as allowed by the registered regular parameters. Its outer lift uses \(D=3{,}571{,}320\) and repair budget \(\tau=2^{-48}\). Write \(\nu\) for the normalized retained balanced row measure. Its TV distance to \(\mu\) is at most \(c=3(q+\rho)\). Indeed deletion and rounding cost at most \(q+\rho\). The sum over old pivots of the absolute sign imbalance of this intermediate measure is at most \(2(q+\rho)\), by testing the heavier sign against the lighter one in each pivot. Trimming the surplus deletes exactly this fraction, and renormalizing a retained set costs its deleted probability. The argument allows any surplus selection and separate rounding in the two sign banks. [Original precision choices](almost-odd-honest-words-and-interpolation-on-the-balanced-shore.md#the-actual-honest-row-distribution) · [Signed mass after separate trims](the-signed-bank-mass-and-native-cost-of-three-position-sat-edits.md) · [Omission replication budget](repeated-star-parities-rigidify-the-full-signed-socket-lift.md#connecting-the-base-without-new-kernel-directions)

Let \(R\) reverse the two right signs. Then $`\nu'=(\nu+R_\#\nu)/2`$ is within \(c\) of \(\nu\) and has exactly the same old signed-pivot marginal. In a complete tuple, sample the same old pivot and the same injection of sixty distinct indices. Within each bank use an optimal coupling of \(\nu,\nu'\) conditional on that old signed pivot for each of its fifteen row draws. The normalized ceiling multipliers are at most \(1+\eta\). The mean number of changed rows per primary star is at most \(A=30(1+\eta)c\). Under \(\nu'\) the price distribution can equivalently be obtained by independently reversing each row of a \(\nu\)-tuple. This leaves \(a,b\) unchanged and resamples \(i,j\) as independent fair binomials conditional on \(a,b\). Call this resampling \(K\). Record the two pairs \((a,i),(b,j)\) as an unordered multiset. An arbitrary per-pivot gauge may exchange the banks. Whole-star complementation commutes with this resampling, and a site rephasing transports the exterior assignment. For any coherent indexed word on the complete base the received count distribution \(H\) satisfies
\[
 d_{\rm TV}(H,HK)\le A+\kappa=:\Delta.
\]
The observable \(O\) changes by at most one for a changed row, so its mean error has the sharper bound \(A+15\kappa\). These estimates include omission stars at arbitrary truth values. A global reversal of all 30 rows of each twin provides the symmetry used later for balancing costs. Independent single-row symmetry in this argument comes from the original folded law and its priced perturbation.

On the proper law \(\nu\) the unmarked quadratic score \(Q\) satisfies \(|Q|\le4\delta+2c\) on every old coherent assignment. Since the two names in a retained row are distinct, independent rounding extends the bound to products of their bit-spin means. For \(K_0\ge60\) indexed copies, the expected product with two distinct indices equals
\[
 \big[K_0 Q(\xi)-K_0^{-1}\sum_{j=1}^{K_0}Q(x^{(j)})\big]/(K_0-1)
\]
where \(\xi\) denotes the vector of means of the indexed spins. This is the sum over all ordered choices minus the diagonal. The one-row marginal of the sixty-index injection is this exact two-index law. Ceiling distortion costs at most \(2\eta\) in the signed score and connector mixing costs at most \(\kappa\) in its absolute upper bound. Thus
\[
 |\mathbb E k-15|\le15B,\qquad
 B=\tfrac{61}{59}(4\delta+2c)+2\eta+\kappa.
\]
[Indexed quadratic identity](endpoint-votes-on-the-complete-complement-paired-printer.md#what-survives-both-lifts)

Under \(K\), \(d\) has the law of the absolute sum of \(k\) fair signs. Hence \(J(k)=\mathbb E_K O=\mathbb E\min(B_k,k-B_k)\) with \(B_k\sim{\rm Bin}(k,1/2)\). The exact compact envelope, or direct enumeration of 31 binomials, gives
\[
 J(k)\ge J(15)+s(k-15),\quad
 J(15)=24285/4096,\quad s=(1-6435/65536)/2 .
\]
Therefore the mean \(O\) for every coherent word on every regular layout is at least \(J(15)-E\), with
\[
 E=15sB+A+15\kappa < 0.000011.
\]
Every signed copy and every permitted repair preserve all row truths for such a word. Since strict passage needs summed loss smaller than \(45P/8\), the seven-row savings bound implies \(h/P>0.04342\).

Now fix any physical exterior before sampling the signed matching. In each signed pool use independent bits with the prescribed fraction of clones set to one. Conditioning each pool at its exact count gives precisely the signed socket distribution. Its inverse probability is at most \((1+60P)^G\) for \(G\) nonempty signed pools. The same bit fraction is used in both signs of each type. Since all sixty types at a star are distinct, its unconditioned marginal is also obtained by choosing one independent bit for each base type. Averaging the coherent bound over that base word gives the same lower mean. In the unconditioned socket draw the \(30P\) two-position rows are independent. Replacing one whole row changes the sum of optimized opposite prices by at most one. Bounded differences at a deficit \(tP\) therefore costs \(\exp(-t^2P/15)\). Sum over \(2^{60P/D}\) exterior words and pay the mode factors once. The registered size test ensures \(G\log(1+60P)/P<5.01\cdot10^{-12}\). For \(t=0.014\) the remaining exponential rate exceeds \(1.4\cdot10^{-6}\). At most \(2\tau P\) same-signed switches change at most \(4\tau P\) row values. This gives, on any emitted regular layout outside that exceptional event,
\[
 \frac{1}{P}\sum O\ge J(15)-E-0.014-4\tau,\qquad h/P>0.0414 .
\]
This is a joint bound on obtaining a regular layout with a violating word. The structural and shuffle checks may separately send the producer to its fixed output. [Exact pool count and registered size test](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md#condition-the-independent-law-at-its-mode) · [Bounded differences](https://doi.org/10.1017/CBO9781107359949.008)

## Near attainment and the stronger perfect-word test

At the genuine honest exterior every star has one entirely opposed bank. Every missing equal pair in the other bank is one exceptional even ternary, so \(k\le15\) and fewer than \(30\cdot2^{-50}P\) stars have \(k<15\). Omission stars have the same property with zero exceptions. Under \(K\), \(J(k)\le J(15)\) for \(k\le15\). On \(k=15\), \(C=0\) and \(G=7\) with probability \(6435/16384\). The histograms and expected-edit bound above show that \(\sum O/P\le J(15)+A+15\kappa\) and more than \(0.39P\) actual stars save seven rows apiece. Their signed whole-star twins have the same savings. Selecting twins in pairs makes the two native losses equal, by exchanging the first and second pivot choices on the twin in its matching bank frame. This works under arbitrary physical pivot gauges. Subtract seven for every selected pivot, stopping at a sum at most \(2(\lceil45P/16\rceil-1)\). The needed count is below \(0.04343P+3\) for sufficiently large \(P\). This proves the stated near attainment at the actual two-word threshold.

At the same honest exterior, both losses can be zero precisely by sharing every pivot with \(O>0\) and making opposite choices at the rest. Under \(K\), the probability of \(O=0\) is \(p_k=\min(1,2^{1-k})\), since all \(k\) orienting signs must agree. At the actual honest word the perfect-pair agreement fraction is within \(\Delta+30\cdot2^{-50}\) of \(1-1/16384\), in particular above \(0.99993\).

There is also a uniform bound when the exterior was chosen after reading the matching. Let \(Z=1_{O=0}\) and \(I=1_{\min(i,j)>0}\). An indicator \(I=1\) means the *first* exterior cannot complete this star perfectly. These events are disjoint. Set \(z=19/10\), \(\epsilon=1/100\) and \(Y=z^Z\epsilon^I\). Under \(K\), \(\mathbb E I=(1-2^{-a})(1-2^{-b})\). All 256 integer cells obey the rational inequality
\[
 1+(z-1)p_k-(1-\epsilon)(1-2^{-a})(1-2^{-b})
 \le 1+(z-1)\{p_{15}+(15-k)/14\}.
\]
It follows that \(\mathbb E Y\le1+m\) at every coherent base word for
\[
 m=(z-1)(p_{15}+15B/14)+z\Delta <0.00006575.
\]
In particular at any coherent exterior with a perfect first completion, the fraction \(Z=1\) is smaller than \(m/(z-1)<0.000074\). For arbitrary physical exteriors the mean of \(Y\) under independent socket bits obeys the same upper bound. Different stars are independent there, so arithmetic-geometric mean bounds the expectation of the product of their \(Y\)'s by \((1+m)^P\). Affected stars under the repair can each increase \(Y\) by a factor of at most \(z/\epsilon\). Markov's inequality, the same signed pool conditioning and the same entropy bound prove, simultaneously in \(x\),
```math
 \#\{O=0\}\log z-\#\{\min(i,j)>0\}\log(1/\epsilon)
 < P\log(z)/8000
```
except on a regular-output event of probability at most \(\exp(-2.8\cdot10^{-6}P)\). The rate follows from \(\log(z)/8000-m-60\log(2)/D-5.01\cdot10^{-12}-4\tau\log(z/\epsilon)\). Consequently any two perfect words at complementary physical exteriors share more than **99.9875%** of their pivots. More generally, for two native losses \(L_0,L_1\), their number of opposite pivots is smaller than
\[
 P/8000 + L_0+L_1 + \tfrac{\log(100)}{\log(1.9)}\min(L_0,L_1).
\]
Outside the zero-price stars, each opposite choice loses at least one ordinary row. Each \(I=1\) costs its first word at least one. Applying the uniform estimate also to the complementary exterior gives the minimum in the display.

The exact rounding precision matters. On a packet with one bank entirely opposed and the other all equal, bias the latter's independent false orientations to \(5/8\), and append every whole-star complement with equal weight. This keeps every signed pair product, the equal counts, and the exact whole-star balance. Its mean \(O\) is \(5807634401025/1099511627776=5.28201\ldots\), below the summed cutoff \(45/8\). At fair slot orientations the same number is \(5.92895\ldots\). The registered small TV error precludes a tilt this large. The fixed fallback has a further explicit exception. At its zero exterior the positive bank is always opposed, and the entire equal negative bank has the same orientation at any fixed offset. Hence \(O=0\) on every fallback pivot, including at the original degree. The clause-based reader below finds the perfect fully complementary pair there.

## Returning the minimum number of common pivots

At any supplied exterior, solve the two threshold inequalities on the measured bank counts. If the two independent one-word minima exceed their respective budgets in either orientation, return those actual minimizing full words and report that joint passage is infeasible. Otherwise the sum test gives a lower bound \(r\) on the number of common pivots. For equal budgets, try pairing actual cost tables with their transposes in word orientation, allowing a permutation of the two pivot values. This needs only the two measured costs for each bank. On a matched population, use the best same gains on whole pairs. A conjugate choice on the mate reverses the two costs, so rounding \(r\) up to an even number suffices. On true coherent quotients the printer guarantees this symmetry. The checker contains both possible outcomes at odd \(r\).

For the remaining integer feasibility test, tabulate prefixes by common count and first loss. At a given key keep the least second loss and its backpointer. Enumerate all four pivot choices, retaining only achievable nonnegative budgets. For pruning, the least remaining sum at a chosen agreement allowance subtracts the largest remaining positive savings, and the individual minima cost nothing to precompute. The smallest attainable final common count is exact. There are \(O(P^2)\) keys per level for the native budgets. The implementation tests geometrically growing caps and sorts for dominance, taking \(O(P^3\log^2(P+2))\) operations and \(O(P^3)\) space on every valid input in addition to native parsing and scoring. Each returned map contains every numbered variable and is rescored on all original clauses. Its default exterior is zero. [Decoder](../experiments/minimum_shared_pivots_for_two_received_sat_words.py) · [Exact constants, budgets and literal replays](../experiments/check_shared_pivot_counts_on_regular_sat_sockets.py)

The finite charts reuse the genuine \(u=128\) table queries of the published 99-variable degree-five source. Each of 96 sampled stars is paired with its full exterior complement. The experiment discards both producer dictators before fitting. Seeds 33407–33412 were examined at the zero exterior. They distinguish infeasible, already passing and corrected cases. The independent two-clone run applies the actual signed socket matching at degree two to the last retained chart, then sets an exterior bit from its received ID modulo 83. This gives a noncoherent input to the same cost calculation. These experiments use selected queries and small socket multiplicities. The growing full-inventory guarantees above use the complete law at \(D=3{,}571{,}320\). [Underlying signed chart sampler](public-pivot-defaults-on-a-satisfiable-folded-sat-source.md)

| Finite received input | \(P\) | All-opposite minimum sum | Minimum common pivots for strict passage | Returned literal losses | Clauses checked, bare / decorated |
| --- | ---: | ---: | ---: | ---: | ---: |
| 33408 | 192 | 1162 | Infeasible | 549 / 549 | 109440 / 144000 |
| 33409 | 192 | 1058 | 0 | 529 / 529 | 109440 / 144000 |
| 33412 | 192 | 1138 | 38 | 539 / 539 | 109440 / 144000 |
| 33412, two clones, unmatched tables | 384 | 2278 | 67 | 1079 / 1079 | 218880 / 288000 |
| Asymmetric, sum bound zero | 32 | 160 | 7 | 85 / 80 | 18240 / 24000 |
| Asymmetric star with its conjugate | 32 | 160 | 0 | 80 / 80 | 18240 / 24000 |
| Fixed fallback at degree 60 | 120 | 0 | 0 | 0 / 0 | 68400 / 90000 |

For the asymmetric control each opposite choice pays either five in the first orientation or ten in the second. With a strict budget of 90 this permits at most seventeen first payments and eight second payments across 32 stars. Seven must keep their pivots equal. The exact-frontier checker also enumerates all 18,496 local cells, 160 separate two-budget instances and a four-pool fixed-count distribution. The original two-pivot obstruction now has a definite scope on the complete regular law. Its fully complementary finite returns can seed a fit, and strict paired passage on typical nonfallback outputs requires the stated number of common pivots. Acquisition of a passing exterior on every YES input remains open. [Earlier finite paired returns](opposite-pivot-completions-beyond-the-pooled-native-sat-cost.md)
