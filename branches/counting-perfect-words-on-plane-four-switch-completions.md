# Counting perfect words on plane four-switch completions

There is a family of connected partial permission graphs with only four-cycle switches in which **every legal completion has an easily constructed perfect word**, while counting the pairs of a legal completion and a perfect word is \(\#P\)-complete under polynomial-time Turing reductions. For a connected plane graph \(G\) with \(m>0\) edges the answer on the original dense half-clique host is exactly \(2T_G(3,3)\). A sparse proper ternary print carries this hardness to exact physical partition functions at the fixed positive activity \(2^{-256}\). With decoration every raw variable can be kept at occurrence at most eight. [Half-clique word bijection](clique-permissions-on-a-fixed-three-occurrence-exact-cover-print.md) · [Prior plane switch geometry](affine-formula-routes.md)

## Legal inputs and their named words

Represent the plane embedding by the cyclic order of darts at each vertex, with darts \(2e,2e+1\) at the two ends of edge \(e\). At each dart \(d\) make a before and an after terminal. Join the after terminal of \(d\) to the before terminal of its successor in the vertex rotation by a forced path of length three, using distinct new internal vertices. At edge \(e\) introduce the four optional edges between its two before and two after terminals. They form a \(K_{2,2}\). All other pairs are known permitted. Requiring exactly two missing edges at each site selects a perfect matching on each \(K_{2,2}\), independently. This gives a simple \(8m\)-vertex physical graph even if the plane input has loops, parallel edges or bridges.

Let \(A\subseteq E(G)\) select which switches cross from one endpoint to the other. On unselected switches match before to after at the same endpoint. On selected switches match before at one endpoint to after at the opposite endpoint. The resulting rings trace the boundaries of the embedded vertex disks and the edge bands in \(A\). If \(k(A)\) counts components including isolated original vertices, their regular neighborhood retracts to \((V,A)\) and has Euler characteristic \(n-|A|\). Each component is a genus-zero surface. The number of rings is therefore
\[
 c(A)=2k(A)-n+|A|.
\]
Each ring alternates one selected edge with a three-edge forced path, so all lengths are multiples of four. Its largest independent subsets are its two alternating half sets. The original completed permission host gives one complete perfect physical word per independent half set. Hence the exact joint count is
\[
 N_0=\sum_A 2^{c(A)}
 =2^{-n}\sum_A4^{k(A)}2^{|A|}=2T_G(3,3).
\]
The last equality follows directly from the subset expansion of the Tutte polynomial for connected \(G\). The underlying weighted medial interpretation is classical. The reduction here supplies explicit two-neighbor permissions, perfect native words, and the fixed-temperature sparse projections below. For a uniform pair, the mode \(A\) has exactly the random-cluster law with \(q=4,v=2\), followed by independent fair choices of ring orientation. Projection and this conditional construction transfer total variation in either direction. [Las Vergnas, planar interpretation at \((3,3)\)](https://www.sciencedirect.com/science/article/pii/0095895688900792) · [Vertigan, planar exact complexity](https://doi.org/10.1137/S0097539704446797)

Vertigan's planar classification makes evaluation at \((3,3)\) \(\#P\)-hard. Disconnected inputs factor over their components. A loop or bridge contributes a known factor three and can be deleted or contracted, respectively. We can thus use a loopless bridgeless connected plane input of minimum degree two for the sparse construction, with single-vertex residuals evaluated directly. Membership of the joint count in \(\#P\) follows by guessing the switch bits and the complete permitted physical word and checking both. On every input in this family choosing any modes and alternating around each ring produces an actual perfect word in polynomial time.

## Fixed-temperature exact counting with bounded occurrences

Use one mode bit per switch and one wire bit per fixed path. Print the two proper signed ternary clauses for each optional edge that forbid a selected monochromatic edge. There are \(8m\) clauses, \(m\) mode bits and \(2m\) wire bits. Each terminal's color is the wire bit plus the distance parity from its designated first end. The properness of these triples follows because consecutive darts at an input vertex belong to different edges in the reduced loopless graph. Write \(H_j\) for the single-clause thermal table at the specified native activity. At fixed modes the decorated sum is proportional to the product of \((1+a)^l+(1-a)^l\) over rings, where \(4l\) is the ring's physical length and \(a=H_0H_2/H_1^2\). [Literal signed comparison weights](sparse-signed-clauses-for-the-loss-of-a-regular-completion.md)

To stretch a wire by \(L\ge1\), use a chain of \(L\) wire bits. Assign its before and after occurrences to opposite ends. For each adjacent pair \(p,q\), print \((p,\neg q,d),(\neg p,q,d)\) for each sign of a new private dummy \(d\). These four clauses lose exactly one for unequal bits, independently of the dummy. All raw names have balanced signs and occurrence at most eight. There are \(R=8mL\) clauses, \(D=2m(L-1)\) dummy bits, and \((4L-1)m\) names in all. The full decorated private sum depends only on the loss because the total number of true literals is \(3R/2\). Its known scale including both anchors is \(K_R=2^{R+1}(H_1H_2)^{R/2}\).

Set \(r=(1-a)/(1+a)\), strictly between zero and one at the registered strength. The transferred signed ring is unfrustrated and now has \(Ll\) comparisons. If \(Z_L\) is the full native partition function, then
\[
 \frac{Z_L}{K_R 2^D(1+a)^{2mL}}
  = P_G(r^L),\qquad
 P_G(x)=\sum_{A\subseteq E}\prod_{\text{rings}}\big(1+x^l\big).
\]
Every summand has reciprocal degree \(2m\), since the lengths \(l\) sum to \(2m\). Consequently \(P_G(x)=x^m Q_G(x+x^{-1})\) with \(\deg Q_G\le m\). This follows by expressing \(x^j+x^{-j}\) recursively as a polynomial in \(x+x^{-1}\). The \(m+1\) lengths \(1,\ldots,m+1\) yield distinct interpolation points. Exact rational interpolation at 2 recovers \(P_G(1)=N_0\). The native prints have polynomial size, as do all rationals in the interpolation since the microscopic activity is fixed. At \(L=1,t=0\) the complete decorated ground-word count also equals \(K_{8m}(0)N_0\).

## A second extraction for the bare physical law

At \(L=1\), let \(j,h\) count monochromatic edges in the chosen and unchosen matchings, respectively. Both are even, because the complement choices themselves form another all-even factor. For \(k\) copies of each signed raw clause with the same raw names and fresh native blocks, divide the true partition sum by \(K_{8mk}\). The result is
\[
 S_k=\sum_{j,h} n_{j,h} (a^j u^h)^k,\qquad
 u=H_1H_3/H_2^2,
\]
where \(n_{j,h}\) counts the raw mode/color words with that pair. This normalization follows by multiplying the four literal truth-count pairs on an optional edge. At \(k=0\) use the known number \(2^{3m}\) of such words.

At \(t=2^{-256}\), direct evaluation of the bare \(H_0,H_1,H_2,H_3\) modulo 121 gives \(86,27,63,11\). The denominators are powers of two. Therefore \(a\) is an 11-adic unit and \(u\) has valuation one. Equality \(a^ju^h=a^{j'}u^{h'}\) first implies \(h=h'\), then \(j=j'\) since \(0<a<1\). All \((m+1)^2\) even-pair bases are distinct. The first \((m+1)^2\) power sums recover the coefficients by Vandermonde inversion. Summing \(n_{0,h}\) gives \(N_0\). Here the raw occurrence grows with \(k\). The reduction for the decorated printer retains bounded occurrence.

An exact bounded-error quantum evaluator for either indicated physical family would decide every NP language by these polynomial oracle reductions, amplifying each call. Under the external premise \(P=BQP\), that would imply \(P=NP\). The reductions require exact values or precision sufficient for their arithmetic. A constant-relative partition estimate or a bounded-variation sample has no such implication from this calculation. In particular the perfect-word existence decision on the entire constructed family is constant.

## Checks

The checker enumerated 1,726 factors on 32 rotation systems, including loops, bridges and parallel edges. It checked 103,380 half sets directly and used the independent four-state Potts spin sum on every input. The stretched checks evaluated 3,170,304 literal rows and verified 55 exact scores. On 37,376 raw words the independent modular calculation used the numbered bare truth counts to reconstruct 77 registered repetition moments. The physical replay scored 64 sparse words on 50,688 rows and a complete 2,784,348-bit word on all 7,146,576 dense clauses at side 24. The predecessor signed-comparison checker also passes after sharing the fixed-path compiler. [Plane construction and interpolation](../experiments/plane_four_switch_regular_completions.py) · [Reproduction](../experiments/check_plane_four_switch_regular_completions.py)
