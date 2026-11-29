# Which pair directions identify the original vote types?

On the original balanced, unsubdivided tripartite random layers, the unsigned pair counts identify the planting up to eight whole-shore orientations with probability tending to one as the number of sites grows. A binary kernel calculation and eight literal checks recover the **complete list of perfect source words** in polynomial time. The conclusion is uniform over allowed reserved signs, matchings, raw site switches, and renamings on the same good scopes. It holds at the original sufficiently large fixed degree and after conditioning on the published expansion and any prescribed fixed incidence girth. Consequently the uniform-witness callback for the balanced physical template is available on this ensemble. [Original random layers](signed-literal-votes-at-a-wrong-parity-minimum.md) · [What the callback samples](completing-uniform-witnesses-on-the-balanced-physical-template.md)

The binary kernel uses a direction omitted by the published nine signed-pair extreme-mode tests. On the fully canonical balanced signing every individual mask matrix annihilates each of the three real type contrasts exactly. On four literal finite inputs none of the 288 numerical starts passed immediately, while the subsequent strict updates reached a perfect word on every input. The original extreme-only rule with an arbitrary-length trajectory on the fully canonical ensemble remains open. [Published rounding rule](rounding-the-signed-pair-spectrum-of-a-wrong-vote-source.md)

## Two sets of neighborhood parity equations

Write \(n\) for the common even shore size, \(D\) for the common fixed degree and \(s=Dn\). Each shore has two equally large hidden types. Every participating half-shore contributes twelve stubs per site to each type triple in its layer. The 64 layers per packet have 33 even and 31 odd type parities. The three stub columns of each triple are independently permuted. Fix a target shore, and form the \(2n\)-by-\(n\) matrix of its unsigned pair counts with sites on the other two shores. It is accessible from the signed-pair blocks by summing all eight and reducing modulo two. The homogeneous incidence kernel determines the three shores under the published expansion. Each row sees exactly \(D/2\) target neighbors in each type, counted with multiplicity. As \(D/2\) is even, every word constant on each of the two target types has zero syndrome.

With probability tending to one these four words exhaust the binary kernel. For a competing word subtract the majority value separately in each type, with either choice at equality. Let \(k\) be its resulting weight, and \(p_0,p_1\le1/2\) the occupied fractions of the two halves, so \(p_0+p_1=2k/n\). First condition on the positions of all occupied target stubs. The other two shores' permutations are independent. In each of their columns the occupied positions are distributed as independent Bernoulli bits of the corresponding \(p_i\) conditioned on the exact count. Each count is a binomial mode of probability at least \(1/(6n+1)\). There is a fixed number of these columns for fixed \(D\). Before conditioning, all \(2n\) tested parities are independent. Each is zero with probability
\[
 \frac{1+(1-2p_0)^{D/2}(1-2p_1)^{D/2}}2
 \le \frac{1+\exp(-2Dk/n)}2.
\]
The conditioning therefore costs a polynomial factor in the probability of all equations holding, uniformly over the original target positions.

For \(k\ge n/D\), union over at most \(2^n\) words; \(2((1+e^{-2})/2)^2<1\). For \(n/(128D)\le k<n/D\) the number of supports is at most \((n+1)\exp[n\log(eD)/D]\). The two-shore parity bound is at most \(((1+e^{-1/64})/2)^{2n}\). At \(D\ge12288\), \(\log(eD)/D<1/1000\), while the negative log of the latter base squared exceeds \(1/100\). Both ranges allow the polynomial conditioning cost.

For \(1\le k\le n/(128D)\), expose the \(Dk\) occupied endpoints on just one other shore. In each column at most \(12k\) of \(6n\) slots are exposed. At most \(12Dk\) remaining stubs in that column belong to any previously seen site. Each conditional repeat probability is at most \(3Dk/n\). Even parities at every endpoint require at least \(Dk/2\) repeats. After union over repeat positions and supports the bound at size \(k\) is
\[
       \left[\frac{en}{k}\left(\frac{12Dk}{n}\right)^{D/2}\right]^k .
\]
The bracket tends uniformly to zero for \(k\le\sqrt n\), and elsewhere up to \(n/(128D)\) it is at most \(128eD(12/128)^{D/2}<1/2\). Summing gives \(o(1)\). Apply this argument to each of the three shores. The full expansion event has probability tending to one and the fixed-girth event has probability bounded below, so conditioning preserves the conclusion. [Original expansion and girth estimates](signed-literal-votes-at-a-wrong-parity-minimum.md)

Gaussian elimination now gives the unordered pair of hidden halves on each shore. The actual literal votes are \(w\oplus\tau\), where \(w\) is the switched planting and \(\tau\) is the three-part type word. This equality persists for every legal reserved signing and matching. The three independent orientations of the recovered halves give eight candidates including \(w\). Check their ordinary losses on the original signed clauses.

## Why the candidate list contains every witness

Let \(G\) consist of the four even whole-shore shifts of the planting, and write \(k=\operatorname{dist}(y,G)\). On the same high-probability event, for any nearest \(g\in G\) and all \(y\),
\[
                         V(y)\ \ge\ V(g)+(D/25)k ,
\]
where \(V\) counts failed signed OR rows. Here the unreserved rows use the original balanced sign schedule, every reserved unmarked row has any odd raw forbidden corner in planted coordinates, and any matching of at most \(n\) rows receives nonzero even raw corners. Each \(g\) satisfies all unmarked rows.

First retain only canonical unreserved rows, before the matching modification. Their fraction is at least \(127/128\). At fixed \(g\), each site has at least \( (127/128)(7/32)D\) incident rows that would be violated by changing this site alone. In one packet there are four possible relative masks with the required bit in this slot, at least seven layers for each mask, and twelve occurrences at the required type triple. The other two slot types are determined by the chosen raw forbidden corner. For \(k\le 2^{-16}n\) the published small-support expansion puts at most \(Dk/256\) changed incidences in multiply hit rows. The remaining susceptible incidences each give a different failure. At most \(k\) of the newly failed rows can be removed by the matching since every such row touches the changed set. At most \(k\) originally failed matching rows can be repaired, by the same incidence bound. This proves the displayed inequality in the small range.

For larger \(k\), let \(m_i\) be the mean planted-coordinate spin on each shore for \(y\). The expected canonical loss is at least \((127/128)(7/64)Dn(1-m_1m_2m_3)\), by grouping rows at each type triple by their four forbidden odd raw corners. The minimum of seven layers for every corner gives the factor \(7/64\). Also \(1-\prod m_i\ge2k/(3n)\). For a nonnegative product orient the means nonnegative by an even shift and bound their product by their arithmetic mean. For a negative product use \(k\le3n/2\). [Literal expectation on these same layers](pinning-one-vote-color-on-switched-matching-sources.md)

For this fixed \(y\), replace the bits assigned to slots in each type column by independent bits with its exact subclass density, then condition on their binomial mode counts. The polynomial conditioning factor is uniform over \(y\), and before conditioning the row failures are independent. Their mean is at least \( (127/128)(7/96)Dk>(9/125)Dk\). The multiplicative Chernoff bound for falling below \(Dk/20\) is at most \(\exp(-Dk/300)\). There are at most \(4(3en/k)^k\) words at distance \(k\), and \(D/300>\log(3e\,2^{16})\) for \(D\ge12288\). The union bound thus holds simultaneously for the entire large range, after paying the fixed polynomial factor. Again lose at most \(2k\) when comparing with the actual matching-modified \(V(g)\). Since \(D/20-2\ge D/25\), this finishes the certificate. Every perfect word is therefore one of the four even translates. A literal test of all eight oriented candidates retains exactly the perfect ones. Sampling the resulting nonempty list uniformly supplies independent, exactly uniform witnesses.

## What happens to the published starts

On the canonical layer schedule with no modified rows, in every one of the eight mask subgraphs each site has equal link counts into both types of either neighboring shore. Its pair sign depends only on the shore pair. The signed matrix annihilates the type contrast supported on any one shore. The contrast sums to zero on that shore, so the centered matrix annihilates it as well. Every nonzero extreme eigenvector is linearly orthogonal to these contrasts. This identity alone gives no bound on the sign pattern of that eigenvector or the trajectory of its strict updates.

The table uses seed 319, one 1,536-degree packet per input, no reserved or marked rows, and the original numerical rounding tolerances. Equivalent even translations share a strict-repair tape of seed 511. The sizes are finite controls of the ordinary permutations.

| Sites per shore | Source clauses | Passing starts of 288 | Passing with repair | Smallest initial loss | Smallest visited loss |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 12,288 | 0 | 224 | 1,344 | 0 |
| 16 | 24,576 | 0 | 224 | 2,688 | 0 |
| 32 | 49,152 | 0 | 224 | 5,376 | 0 |
| 64 | 98,304 | 0 | 220 | 10,752 | 0 |

There is also a computable lower bound on the required number of updates on the high-degree ensemble. The published ordinary-loss bound forces each passing word to have \(m_1m_2m_3>1/9\), including its favorable even translation. If the initial absolute correlations are \(a_i\), each single-site change increases their sum by at most \(2/n\). Thus any passage requires at least \((3\sqrt[3]{1/9}-\sum_i a_i)n/2\) updates whenever this is positive. Every constant orientation of the literal votes has \(a_i=0\). Its first passage requires more than \(0.72n\) updates on the good inputs. The type decoder supplies all the absolute correlations directly from the printed rows. Independent replay also checked ten renamed, switched kernel decodings, twelve exhaustively identified perfect words and 13,312 nearest-center loss comparisons. [Original menu replay and binary decoder](../experiments/spectral_repair_on_unsubdivided_vote_layers.py) · [Literal checks](../experiments/check_neighbor_type_kernels_on_vote_layers.py)
