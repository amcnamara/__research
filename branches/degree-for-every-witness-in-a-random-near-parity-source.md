# The degree needed to keep every satisfying word near parity

Fix a parity-error tolerance \(0<\epsilon<1\) and a prescribed finite incidence girth. On a growing regular tripartite source, independently choose each unmarked clause's forbidden corner uniformly among the four odd patterns, including \(111\). Marked clauses form a matching and forbid nonzero even corners. The all-zero word is perfect. The degree needed for **every** perfect word to miss fewer than \(\epsilon m\) preferred parity equations, with high probability, is

\[
                 \log_{4/3}(1/\epsilon)+O(1)
\]

as \(\epsilon\) tends to zero in this ensemble. The lower bound holds on every regular tripartite scope of degree at least eight. The upper bound uses a growing family of regular scopes, and holds uniformly in the choice of a matching of size at most \(\epsilon m/2\) made before the unmarked corners are drawn. Parameters are fixed first and the number of sites then tends to infinity. The tolerance concerns all satisfying assignments, as in the near-parity YES promise. [Original promise and other conditions in its reduction](high-girth-near-parity-gap.md)

## A perfect word with many parity errors

Use \(n\) sites per color, degree \(d\), \(m=dn\) rows and incidence matrix \(A\) over \(\mathbb F_2\). For a marked set \(E\), the preferred parity right side is \(\mathbf 1_E\): on an unmarked row parity zero avoids the forbidden corner, and on a marked row parity one does. Write \(e=|E|\). In the first color, a site is free if no incident unmarked row has the singleton forbidden corner at that site. Let \(b_v\in\{0,1\}\) indicate incidence to a marked row. Conditional on \(E\), these free-site indicators are independent, since each row meets the first color exactly once. Their probabilities are \((3/4)^{d-b_v}\).

Turn on all free first-color sites and leave the other colors at zero. Every marked row sees zero or a singleton, which avoids its nonzero even forbidden corner. All unmarked rows are also satisfied by construction. The number of errors of this perfect word is exactly

\[
               e+\sum_{v\ {\rm free}}(d-2b_v).
\]

Writing \(p_d=(3/4)^d\), its expected fraction of errors is

\[
             p_d+\frac{e}{dn}\left[1+\frac{d-8}{3}p_d\right] .
\]

For \(d\ge8\) this is at least \(p_d\). Changing one free-site indicator changes the fraction by at most \(1/n\), so its probability of falling below \(p_d-u\) is at most \(\exp(-2nu^2)\) for each \(u>0\). Thus when \(\epsilon<p_d\), with probability tending to one the every-witness promise fails although zero still satisfies every clause. The lower bound allows an arbitrary choice of the marked nonzero even corners.

## Scopes with enough odd rows at every distance

For the upper bound use \(d=24b\), where \(b\) is a fixed positive integer. Overlay \(b\) independent degree-24 allocations on the same sites, using distinct row labels in each layer. In a layer and color assign the \(24n\) slots to the \(24n\) row labels by a uniform bijection. Put \(G=\{0,\text{ the three flips of two entire colors}\}\) and \(i(x)=\min_{g\in G}|x+g|\). The degree-24 soundness estimate on each layer, followed by summation, gives with probability tending to one

\[
                         |Ax|\ge (7/36)d\,i(x)
                         \qquad\text{for every }x .
\]

In particular the kernel is exactly \(G\). The scope is connected, since a separate component would permit another two-color flip on just its sites. [Degree-24 soundness proof and allocation model](sampling-the-cold-native-xor-phases.md#soundness-at-every-distance)

There is a stronger simultaneous small-support bound. Fix \(i\) selected sites, with \(1\le i\le n/(256d^2)\), and reveal their \(di\) incidence labels one slot at a time. Let \(L\) count the labels repeating a previously touched row. Within each layer there are at most \(24i\) previously touched rows. In the current color-layer at least \(24n-24i\) labels remain available. Thus each new exposure has conditional repeat probability at most \(2i/n\), including under sampling without replacement. A fixed set of \(2i\) exposure times consists of repeats with probability at most \((2i/n)^{2i}\). Taking unions over times and selected sites gives

\[
 \Pr[\text{some set of size }i\text{ has }L\ge2i]
 \le {3n\choose i}{di\choose 2i}(2i/n)^{2i}
 \le [3\exp(3)d^2 i/n]^i .
\]

Throughout the specified range this is bounded by a summable geometric sequence, and the bound at each fixed \(i\) tends to zero. A row with \(u\ge1\) selected sites loses \(u-(u\bmod 2)\le2(u-1)\) from the total incidence count to the odd-row count. Hence, with probability tending to one, \(|Ax|\ge(d-4)i(x)\) for all words at positive distance at most \(n/(256d^2)\), by applying the bound to a nearest representative.

These two estimates can be imposed together with any fixed minimum girth greater than four. For completeness, the matching strata are the \(3b\) independent layer-color bijections. Count unoriented simple incidence cycles shorter than the specified girth. At each fixed length there are finitely many types of vertex colors, row layers and numbered variable slots. The expected count of each compatible type has a finite limit: each abstract vertex has order \(n\) possible labels and each distinct specified matched edge costs order \(n^{-1}\). More precisely, a stratum prescribing \(j\) distinct matches has probability \(1/(24n)_j\), with the falling factorial convention. For each fixed factorial moment, vertex-disjoint cycles give the product of their limiting means, since their embeddings and match probabilities factor to leading order. Any overlapping component of distinct cycles has more edges than vertices and contributes \(O(1/n)\). Thus the count has factorial moments converging to those of a Poisson variable with finite mean \(\lambda\). Bonferroni bounds give probability tending to \(e^{-\lambda}>0\) of no such cycle. Conditioning preserves the two high-probability scope estimates and excludes repeated scopes and pairs. This supplies growing scopes for each fixed choice of parameters; it makes no algorithmic assumption about certifying their all-word soundness from an arbitrary input.

## Excluding every distant perfect word

Fix such a scope, any matching \(E\) with \(e\le\epsilon m/2\), and any assignment of its marked forbidden corners. If a word misses at least \(\epsilon m\) preferred parities, then \(di(x)+e\ge\epsilon m\), since a nearest representative changes at most \(di(x)\) raw row parities. Thus \(i=i(x)\ge\epsilon n/2\). At most \(i\) of the odd rows of \(Ax\) can belong to \(E\): each one must meet the representative's support, and the marked rows are disjoint. Consequently there are at least \(|Ax|-i\) independent unmarked rows each excluding this word with probability \(1/4\). At distance \(i\) there are at most \(4\binom{3n}{i}\) words.

* For \(i\le n/(256d^2)\), the probability of any such perfect word at distance \(i\) is at most \(4[(6\exp(1)/\epsilon)(3/4)^{d-5}]^i\).
* For \(i>n/(256d^2)\), it is at most \(4[768\exp(1)d^2(3/4)^{7d/36-1}]^i\).

Both brackets are at most \(1/2\) when \(d\ge480\) and \((18/\epsilon)(3/4)^{d-5}\le1/2\). For the second bracket one may replace \(768\exp(1)\) by 2304; the bound at \(480\) is below \(1/2\) and the logarithm is decreasing thereafter. Summing the two ranges from \(\lceil\epsilon n/2\rceil\) gives failure probability at most \(8\,2^{-\lceil\epsilon n/2\rceil}\). More explicitly, let \(d_0\) be the first positive multiple of 24 with \((3/4)^{d_0}\le\epsilon\). The free-site test excludes every smaller multiple. The degree \(d=\max(480,d_0+24)\) suffices because \(36(3/4)^{19}<1\). Thus for \(d_0\ge456\) the necessary and sufficient bounds differ by at most one degree-24 layer.

The unmarked rows also have full rank modulo \(G\) on these scopes. A positive-distance word has more than \(i(x)\) odd rows by global soundness, while the matching can erase at most \(i(x)\). Elimination therefore finds a full row basis with zero right sides. This addresses an informed choice of basis; exclusion of improving completions in a predeclared unsigned basis is a separate question.

The finite controls enumerate 608,544 small signed formulas on 25 matchings, comparing the complete law of the free sites and the mismatch counts with the formulas above. They also test 516 conditional collision probabilities. At \(\epsilon=2^{-256}\), the necessary multiple of 24 is 624 and the certified sufficient degree is 648. At \(2^{-512}\) these numbers are 1248 and 1272. These degree values follow from exact rational inequalities; the growing scopes are supplied by the probabilistic construction. [Reproduce the degree checks](../experiments/check_degree_for_near_parity_witnesses.py)
