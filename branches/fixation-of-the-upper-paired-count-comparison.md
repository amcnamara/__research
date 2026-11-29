# The least upper comparison fills every slot on the paired expander

From the actual dense passive counts on the four-lane split expander, the smallest coordinatewise upper Markov chain valid for all hidden core lanes and guards reaches the all-two array within \(O_D(\log k)\) clock time with probability \(1-k^{-D}\) for any fixed \(D\). At \(O(k)\) time its failure probability is exponentially small. On the same initialization the largest universal lower chain empties within \(O_D(\log k)\). Both endpoints are absorbing in their respective comparisons. The actual native trajectory uses labelled core bits and can move when either comparison has already fixed. [Largest lower chain and true marked events](keeping-lane-identities-on-the-native-split-walk.md) · [Exact honest posterior](filtering-the-two-native-core-lanes-from-counts.md)

## The sharp upper generator

Let \(y_j\in\{0,1,2\}\) be the count at each aligned slot of the two core fibers at its site. Every \(P\) site has seven slots and every \(Q\) site six. The hidden domain includes every compatible choice of lane labels and every guard and dummy word. For an upper chain take the **maximum** birth rate and **minimum** death rate attainable at each count coordinate. In units of \(1/3\), the neutral contributions at \(j\) are
\[
             b_j=\min(y_{j-1},2-y_j),\qquad d_j=(y_j-y_{j+1})_+ .
\]
An inlet of count zero receives an additional birth numerator two whenever its donor outlet count is positive. An outlet of count \(h\) facing \(u\in\{0,1,2\}\) empty inlet pairs has additional death numerator \((h+u-2)_+\). There is zero forced pin death at \(P\) because its guards can shield all live pin bits. Every coordinate extremum is attained by aligning the local lanes and setting the exterior guards. All required birth maxima and death minima are sharp separately. These rates are monotone in the exterior counts in the directions for an upper coupling. The initial-rate and ordered-coupling argument for the lower chain, with the inequalities reversed, shows this is the least of the universal single-coordinate upper chains. [Literal rate checker](../experiments/check_paired_core_counts_in_the_split_walk.py)

Write \(S=\sum_j y_j\) with maximum \(N_0=26k\). A neutral edge \((a,b)\) contributes \(\min(a,2-b)-(a-b)_+={\bf1}_{a=b=1}\) to \(3\mathcal L S\). A directed graph arc contributes
\[
               2u{\bf1}_{h>0}-(h+u-2)_+\ \ge\ 0 .
\]
In particular \(S\) is a submartingale everywhere. A completely full donor site facing a completely empty receiver contributes two to \(3\mathcal L S\) on that arc.

## A gain on one clock interval

At a site whose slots are neither all zero nor all two, at most two neutral moves suffice to create an adjacent \(1,1\) pair. If the pattern already contains one, leave it. Otherwise a cyclic descent has type \(1,0\), \(2,1\) or \(2,0\). Raise the second entry to one if it is zero, then lower the first to one if it is two. Each required rate is at least \(1/3\) irrespective of the exterior.

Realize the comparison with four independent birth opportunities and four death opportunities, each of rate \(1/3\) per position. Accept as many levels as indicated by the numerator. A site has total opportunity rate at most \(56/3\). Prescribe the needed marks in separate thirds of a unit interval and silence all other opportunities at that site. The probability is at least \(e^{-56/3}/81\), giving an integrated neutral drift of at least \(1/9\) on the last third. A full-to-empty arc stays so over the unit interval if its two sites receive no opportunities, with probability at least \(e^{-112/3}\). Its integrated drift is then \(2/3\). All other drift summands are nonnegative. By linearity of expectation we can charge each nonpure site and each full-to-empty arc its own contribution, even when events share clocks.

Let \(H\) be the number of nonpure sites, \(B\) the number of full-to-empty arcs, and \(U=\min(S,N_0-S)\) at the start of the interval. The full and empty site counts are at least \(S/14-H\) and \((N_0-S)/14-H\) respectively. At least one fifth of the smaller full-set cut side leaves the full set, by the given undirected expansion and the Eulerian orientation. At most \(2H\) such arcs terminate at nonpure sites. Thus \(B+(11/5)H\ge U/70\), whence \(B+H\ge U/154\). Taking \(c=e^{-40}/154000\), every starting array satisfies
\[
               \mathbb E_y[S(1)-S(0)]\ \ge\ c\,U .
\]
The expansion hypothesis is the one already used by the registered paired-expander construction. [Graph and boundary constants](failed-clause-repair-on-a-paired-bipartite-expander.md)

## Reaching the full array from the passive initialization

Endpoint deviations of any fixed linear size over one time unit have exponentially small probability, uniformly over starting arrays. To check this, couple two copies with the same opportunity clocks. A changed position can affect acceptance at itself, its two cycle neighbors and at most two positions across an arc. Each of those positions has total opportunity rate \(8/3\). A discrepant update increases their \(\ell_1\) distance by at most one. The expected distance grows by at most \(e^{16t}\) through time \(t\), times the initial distance. The backward conditional-expectation martingale for \(S(1)\) thus has jumps of size at most \(e^{16}\) and predictable quadratic variation at most \(35k e^{32}\), since there are \(13k\) count positions. The bounded-jump exponential martingale gives the claimed linear-deviation tail. [Same finite-time inequality on the original native clock](inlet-position-and-passage-in-the-native-split-walk.md)

At the canonical word \(S=10k\), and the exact passive initializer has \(S\ge9k\) except with probability \(2^{1-9k}\) for large \(k\). Whenever \(8k\le S\le9k\), the one-unit mean gain is at least \(8ck\). Thus a downward endpoint step there has probability \(e^{-\Omega(k)}\). From \(S\ge9k\) a jump below \(8k\) over one unit also has exponentially small probability since the mean never decreases. Over any polynomial number of integer times the chain therefore stays at or above \(8k\) except with exponentially small probability. Between those times a further decline of \(k\) has exponentially small probability by the nonnegative drift and the unit-jump martingale bound. [Passive Hamming bound](receiver-protection-in-the-unit-rate-split-walk.md)

Let \(A_j\) be the event of staying above or at \(8k\) at the integer times through \(j\). On \(A_j\), \(U\ge(4/9)(N_0-S_j)\). Dropping trajectories that leave the band only lowers the next nonnegative deficit. Consequently
\[
 \mathbb E[(N_0-S_j){\bf1}_{A_j}]\le26k(1-4c/9)^j .
\]
An unfilled array has integer deficit at least one. Taking \(j=C_D\log k\) or \(j=k\) gives the two claimed confidence levels since the full array is absorbing. The native microscopic walk itself eventually reaches zero core activity on every finite graph. From every word with positive loss it has a positive-probability sequence deleting a one from each chosen failed effective row until it reaches a satisfying configuration. Its polynomial-time hit probability under the stated passive initialization remains open.

The checker exercises all 2,912 nonpure site patterns, 16,640 exact cuts and 700 full generator comparisons. On the finite canonical controls at \(k=4,16,64\) the upper process fixed after 6,289, 24,976 and 92,738 of its own uniformized opportunities. These runs measure the comparison law. [Upper fixation controls](../experiments/check_fixation_of_the_upper_core_counts.py)
