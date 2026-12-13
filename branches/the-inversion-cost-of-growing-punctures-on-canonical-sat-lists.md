# Counting pairs of ordered clauses after deletions

Let \(x\) satisfy a globally lexicographically sorted list of \(m=7\binom n3-r\) distinct proper signed ternary clauses. Each row is sorted by address, then the list is sorted by its three (address, negative-sign) fields. For every fixed confidence \(\gamma>0\), the shared inversion price of returning a named witness throughout the range \(0\le r<D_{\min}\) is
\[
                 \boxed{\tfrac12\log_2(1+r/n)+O_\gamma(1).}
\]
A deterministic polynomial-size ordinary Boolean circuit attains the upper. The lower allows arbitrary size and independent fair inputs, with every NOT charged. The signed address threshold \(D_{\min}=(1-o(1))\binom{n-1}2\) is defined below. In particular this gives a growing, matching upper and lower between linear and quadratic deletions. The predecessor gave exactly one inversion at saturation and through linear omissions, and an upper of \(\tfrac12\log_2(r+1)+O(1)\) farther out. With freely indexed rows the exact deterministic cost in this same range is \(\lceil\log_2(n+1)\rceil\). [Canonical predecessor](named-sat-witnesses-on-globally-sorted-clause-lists.md) · [Sharp indexed comparison](sharp-positive-address-comparisons-on-punctured-sat-lists.md)

There is also a cost independent of the selected circuit. If two such actual arrays are bitwise comparable and \(d\) distinct named truth bits decrease from the first unique word to the second, their common per-array omission budget satisfies \(d=O(1+\sqrt{r/n})\). On a chain these bits can each drop only once. With \(d\) terminal sites there are comparable endpoints at \(O(nd^2)\) omissions, and there is a single sorted chain with \(d\) separate drops at that same order. This distinction matters because simultaneous changes between two reports alone give only one signature transition.

## A positive statistic sensitive to the order

Mark a received row when its second literal is negative and its third address is odd. Both are positive raw bits. Count pairs of marked rows whose ordinals differ by exactly two:
\[
        S=\sum_{t=0}^{m-3} f_t f_{t+2}.
\]
Grouping the full saturated catalogue by signed first and signed second literal leaves a consecutive sublist indexed by third name \(k=j+1,\ldots,n\). If both earlier literals are false, precisely one third sign per \(k\) survives. If either is satisfied, both third signs survive. In the group with first name \(i\), its false sign and negative second literal on \(j\), a true \(x_j\) gives single entries. Two steps advance \(k\) by two, preserving oddness. A false \(x_j\) gives double entries. Two steps then advance \(k\) by one and no pair qualifies. The satisfied first sign also produces doubles. Thus pairs lying within one group contribute exactly
```math
 W_x=\sum_{j=1}^n w_jx_j,\qquad
 w_j=(j-1)\#\{k:j<k\le n-2,\ k\text{ odd}\},\qquad W=\sum_jw_j.
```

A pair reaching a different negative-second group must straddle an intervening positive-second group of length one. It has exactly one intervening row. Such a positive group requires second name \(n-1\), third name \(n\) and a false first sign. There are at most \(n-2\) of them. At the end of the preceding negative group, and at the beginning of this new negative group, the respective third addresses are both \(n\). Hence there are **no crossing hits at even \(n\)**. For odd \(n\) at most \(n-2\) hits cross. Write \(b_n=0\) at even \(n\), and \(b_n=n-2\) at odd \(n\).

Removing one row changes \(S\) by at most one up or two down. With consecutive mark bits \(a,b,c,d,e\), deleting \(c\) removes terms \(ac,bd,ce\) and adds \(ad,be\). Pad either end by zero to include terminal deletions. The bounds follow for all five-bit patterns. Every satisfiable input is an \(r\)-deletion of the catalogue for each of its witnesses, giving
\[
               W_x-2r\ \le S\ \le W_x+b_n+r.
\]
The same independent test at lag four, using third addresses ending in binary 11, also separates single and doubled entries. It has an \(O(n)\) boundary term and a larger per-deletion error. [Exact local deletion lemma](../lean/SortedSATLagRank.lean) · [Raw pair counter and circuit](../experiments/omissions_for_comparable_sorted_sat_words.py)

## The named observations and the range of the theorem

The positive indexed-list construction gives one genuine wire \(u_j=1-x_j\) for every \(j\) when \(r<D_{\min}=\min_j D_j\). Specifically, let \(l_j,u'_j\) count strict binary submasks and supermasks of address \(j\) among the nonzero named addresses. Write \(B=\binom{n-1}{2}\). The sharp freely indexed radius for the individual wire is
\[
 D_j=\binom{n-1-\min(l_j,u'_j)}{2}
       +\max\!\left(0,l_j u'_j-\binom{\max(l_j,u'_j)}2\right).
\]
It lies below or at \(B\), and \(D_{\min}\ge B-O(n^{3/2})\). These rowwise threshold circuits accept the exact canonical arrays used here. Their sharp indexed lower permits free permutations of row positions. Our new pair count reads the actual global order. We use the certified interval for acquiring all \(u_j\). The remaining unique-word radii \(D_{\min}\le r<B\) are open for this bound on canonical arrays. [Sharp row tests and their indexed counterexamples](sharp-positive-address-comparisons-on-punctured-sat-lists.md)

Since the \(u_j\) are increasing functions of the raw bits, any comparable pair of valid inputs yields truth words \(x\ge y\). Since \(S\) is also increasing, the preceding inequality shows
\[
       \sum_{j:x_j>y_j} w_j\le b_n+3r.
\]
Put \(H=\max(1,\lfloor\sqrt{n(n+r)}\rfloor)\). Only \(O(1+H/n)\) sites have \(w_j<H\). For \(n-j\ge 8\) there are at least \((n-j)/4\) eligible odd starts, giving \(w_j\ge(j-1)(n-j)/4\ge(n-1)\min(j-1,n-j)/8\). The last eight positions cost a constant. Thus the number of changed sites is at most the number of these light sites plus \((b_n+3r)/H\), as claimed. This also bounds the number of strict changes of the entire output along a comparable chain. Every distinct change consumes at least one new site.

## A polynomial circuit reaches the height bound

Raise each weight to \(v_j=\max(w_j,H)\). The ordinary, positive integer sum
\[
     T=S+\sum_j v_j u_j
\]
lies between \(W-2r\) and \(\sum_j v_j+b_n+r\). The two endpoints are within \(O(n+r)\) of one another since only \(O(1+H/n)\) weights were raised. Therefore \(R=\lfloor T/H\rfloor\) lies in a specified interval of \(O(1+\sqrt{r/n})\) integer levels. This is a bound on its range for every individual input.

For each \(j\), compile the positive sum \(T_j\) omitting that wire's \(v_j\) copies. At known level \(a=R\), the positive test \([T_j\ge aH]\) returns \(x_j\). If \(u_j=0\) the sums agree. If \(u_j=1\) their difference is at least \(H\) and the quotient drops at least one. Publish all required threshold circuits by replicating integral weights and sorting Boolean inputs through AND/OR comparators. All weights and sums have polynomial magnitude. Including the \(n\) omitted-input versions, \(O(n^4\log^2 n)\) positive gates suffice for these sum tables and the original naming thresholds. Binary search on the fixed interval of rank values uses one shared inversion per level of the search tree. At a given depth, take the OR of the positive mid-threshold tests gated by the existing interval flags, invert that one common wire, and refine all flags. A positive OR over the selected level then reports each named bit. This prices the ordinary readout without an exponential truth table or a comparison oracle. [Rank loss under omission of a charged bit](../lean/SortedSATLagRank.lean)

## Actual comparable inputs with growing omissions

Let \(2\le d\le n-2\), take the last \(d\) names as the moving ones, and lower them from one to zero in succession. A triple containing \(t\ge2\) moving names visits \(t+1\) forbidden corners along the chain. Retain only the \(7-t\) common signed rows on it. On every other scope retain all seven rows of the current word's catalogue. When a retained scope has one moving name, it is the last address. Updating that name only raises the final sign on the singleton row with both earlier literals false. The updated string stays in the same sorted slot. The other signed rows on this scope, and the retained rows on the multiply changing scopes, have fixed positions. This produces a single positive chain with budget
\[
          r_0=2(n-d)\binom d2+3\binom d3 .
\]
There are \(d+1\) distinct decreasing outputs. We can retain all seven rows on every \((1,2,j)\) to force the whole named word, and remove additional fixed positions elsewhere to reach any given \(r\ge r_0\) as long as at least \(7(n-2)\) rows remain. For all large \(n\) in our range this last condition holds. Choose \(d\) of order \(\sqrt{r/n}\) when this quantity grows. At bounded ratios the claimed lower is up to an additive constant. A fixed tape in a \(q\)-NOT circuit splits the chain into at most \(2^q\) intervals of increasing reports. Each interval can succeed on at most one of the forced decreasing words. Confidence \(\gamma\) on every input implies \(2^q\ge\gamma(d+1)\), with every tape input inversion charged. This proves the lower for any circuit size.

For just **two endpoints** on the same last \(d\) names, retaining their six common clauses on every multiply changing triple costs \((n-d)\binom d2+\binom d3\) omissions per input. No necessity of this exact simultaneous price is assumed. The checker computes the exact optimum for any two finite truth words as the full length minus the longest subsequence pairing of raw rows with bitwise inclusion, preserving both orders. This is the usual longest-common-subsequence recurrence with an allowed-pair predicate. A bit-parallel implementation stores the successive prefix-length increments. Its reconstructed subsequences are independently verified as full positive arrays. Among all decreasing word pairs at \(3,4,5,6\) names the terminal construction attains the minimum for each \(d\). At six names these exact prices from \(d=1\) through \(6\) are \(0,4,10,16,20,20\). On 39 specified terminal endpoint pairs through 24 names the simultaneous count was exact in every case. The general theorem concerns its order and the whole chain above.

The literal census checks both lag-two and lag-four counts on 2,040 full truth words through ten names, inspecting 2,597,024 pairs of rows. The one-deletion test covers 22,528 window deletions and attains each allowed change. Paid circuits were evaluated on fully encoded lists at five, seven, eight and nine names. With eight names and two deletions a three-NOT implementation improves on the exact four required by the freely indexed representation. At \(n=65{,}536\), a symbolic count for \(r=n\) gives ten levels and four inversions. At \(r=n^2/16\) it gives 324 levels and nine inversions, versus seventeen on the indexed input. These larger prices use the proved circuit counts. Complete raw gate traces were evaluated on the smaller inputs. The family has a uniform polynomial-time witness algorithm, so the bounds price inversion resources. [Independent alignments, circuits and chain scores](../experiments/check_omissions_for_comparable_sorted_sat_words.py)
