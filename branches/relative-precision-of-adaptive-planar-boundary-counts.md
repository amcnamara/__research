# The relative precision of adaptive planar boundary counts

There are two explicit plane near-triangulations with \(11+3n\) vertices apiece whose answers to the same alternating four-cycle precoloring are opposite. Attach any unpinned planar exterior to their four corresponding boundary legs and count the full pairs of a permissible completion and a perfect native word. The largest relative tolerance needed for the two answers to share a common estimate, over **all** exteriors of arbitrary size, is
\[
                              \delta_n=\frac{5}{1+8\cdot2^n}.
\]
A constant-size exterior attains it. One pin anywhere gives the same threshold. Two pins in the exterior give counts in ratio \(3/2\) on this family.

The observer knows the size, boundary order and two possible inputs. Its access to the chosen interior is through the stated closure counts. A relative estimate on a true total \(t\) can be any number in \([(1-\delta)t,(1+\delta)t]\), including zero when \(t=0\). At \(\delta\ge\delta_n\) every cap has an answer valid on both inputs. Even an adaptive randomized observer can be given the same fixed answer function for every choice. Below this threshold one query separates the two particular inputs. This is an information bound for robust numerical observations. A procedure receiving the full graph can inspect its interior. [One specific exact count and its precision](one-unpinned-count-recovers-all-four-cycle-extension-counts.md)

## Four small exteriors determine the best numerical test

The published four-ray coloring count cone describes the boundary of any unpinned plane cubic disk. Dvořák and Lidický prove containment in Theorem 5 and give the four rays in Lemma 6 and Figure 3. Here is the specialization needed for relative measurements. With \(A,B,C,D\) the numbers per specified difference word of types \(aaaa,aabb,abab,abba\), an unpinned cap's nonnegative profile \(a,b,c,d\) obeys \(a+c=b+d\). Its total after closing the source is
\[
                   3Aa+6Bb+6Cc+6Dd.
\]
The coefficients count the actual choices of the three edge colors. The four ray profiles put a one at each indicated coordinate pair and zero elsewhere. For an arbitrary cap, its coefficients at \(AB,AD,BC,CD\) are respectively \(\min(a,b),\,a-\min(a,b),\,b-\min(a,b),\,c-b+\min(a,b)\). All are nonnegative. The exteriors joining legs into adjacent pairs by two wires realize \(AB\) and \(AD\). Placing a cubic vertex on each pair and connecting the two vertices realizes \(BC\) and \(CD\). A wire can be replaced by \(K_4\) with one edge cut open, with two extensions for each wire color. The complete graph can therefore be connected and simple even when the exterior alone consists of two separate wires. [Dvořák and Lidický, *Coloring count cones of planar graphs*, Journal of Graph Theory 100 (2022)](https://doi.org/10.1002/jgt.22767) · [Native color-to-word bijection](regular-half-clique-completion-inside-a-cubic-graph.md)

For **any two sources** the maximum common-estimate threshold is attained on a ray. Indeed \(|s-t|/(s+t)\) for a nonnegative combination of count pairs is at most the maximum of that expression on the summands. Give the zero pair value zero. If individual ratios are desired and every nonzero cap has a positive denominator, those ratios lie between the two extreme ray ratios. This handles rotations, reflections and arbitrary nonnegative mixtures of exteriors.

## Equal-size opposite decisions with a sharp ratio

Start with the two actual sixteen-face disks of the earlier exact-count construction. Their triples \(x=A+2B,\ y=C+D,\ z=A-B=D-C\) are \(16,16,-8\) and \(16,16,4\). Join \(n\) copies of the unpinned six-vertex cube piece in series. Its spectrum is \(2,4,2\). On the primal side each join glues two consecutive boundary sides in reverse orientation, keeps the quadrilateral outer boundary and adds six bounded faces and three vertices. The cube's positive constant orbit precludes either opposite diagonal. In the starting disks both three-color types occur, which also excludes both diagonals. Thus the growing primal graphs are simple. The named alternating precoloring, say \(0,1,0,1\), requires \(A>0\). Writing \(k=2^n\), the resulting per-word profiles are

| Source | \(A\) | \(B\) | \(C\) | \(D\) |
|---|---:|---:|---:|---:|
| \(H_0\) | 0 | \(8k\) | \(8k^2+4k\) | \(8k^2-4k\) |
| \(H_1\) | \(8k\) | \(4k\) | \(8k^2-2k\) | \(8k^2+2k\) |

These are obtained by componentwise multiplication of the three eigenvalues. The \(AB\) and \(CD\) caps give identical totals on the two sources. The \(AD\) cap maximizes the ratio \(T_1/T_0\) at \(r_+=(4k+3)/(4k-2)\), while \(BC\) minimizes it at \(r_-=(4k+1)/(4k+6)\). Since \(r_+>1/r_-\), the largest threshold is \((r_+-1)/(r_++1)=5/(8k+1)\). At the endpoint the common answer \(2T_0T_1/(T_0+T_1)\) has the claimed relative errors. Both true totals vanish together on a zero cap. [The two seed triangulations and the cube eigenvalues](one-unpinned-count-recovers-all-four-cycle-extension-counts.md)

A single edge forbidden the distinguished color keeps exactly two thirds of every closed unpinned total by global palette symmetry. For two pins take the \(AB\) cap, putting one pin on each wire. An all-equal boundary and the \(aabb\) boundary now each have two assignments of colors. The totals are proportional to \(2(A+B)\), giving \(16k\) versus \(24k\). The common-estimate threshold is \(1/5\) at every \(n\). Both pins can be put on disjoint internal triangle edges opposite the wire incidences at their respective diamonds. Expanding every vertex to a triangle retains every proper coloring and gives a common legal reference consisting of all the triangles. All these counts are counts of original perfect pairs on the simple permission graphs. The construction uses actual marks and an actual completion for the stated source.

## Several copies in one connected planar query

An observer may insert \(m\) copies of the same hidden disk into disjoint holes of a single plane network. It may wire different copies to each other and may close cycles through many copies. All connections outside each hole respect its cyclic order, up to a dihedral symmetry. Freeze all copies except one. The entire complement is a planar exterior of that hole and hence obeys the single-copy ratio bounds. Replacing all \(m\) disks successively gives
\[
                         r_-^m T_0\le T_1\le r_+^m T_0 .
\]
The inequalities also cover vanishing counts throughout the replacement sequence. One mark anywhere in the whole closed network again multiplies both final totals by \(2/3\). They need no conditional independence.

The upper ratio is **attained even with connected output**. Take \(m\) copies of the \(AD\) test. Join them in a chain by removing one exterior cubic vertex in each of two successive components and identifying their three dangling edge positions. Three nonzero colors with sum zero are all distinct. Each ordered triple occurs equally often, so the new total is the product of the two old totals divided by six. Any pairing at a degree-three connector is planar after choosing the orientation of the new piece. Different diamond vertices serve as the two connectors in intermediate components, outside all test interiors. A final triangle expansion preserves the count and supplies the reference. The total is \(6^{1-m}\) times the original product. Consequently the exact worst common-estimate threshold over networks with at most \(m\) copies is
\[
                        \frac{r_+^m-1}{r_+^m+1}.
\]
For fixed \(0<\delta<1\), separating the pair at relative tolerance \(\delta\) needs strictly more than \(\log((1+\delta)/(1-\delta))/\log r_+\) copies in one count. This is \(\Theta_\delta(2^n)\). Polynomially many explicit copies still admit common answers at any inverse-polynomial relative tolerance for all sufficiently large \(n\). A succinct powering oracle could represent the exponential number of copies with a short expression. Evaluating its count is an additional computational operation.

Signed postprocessing also has a quantitative cancellation cost. If \(\sum_i c_iT_{0,i}=0\) and \(\sum_i c_iT_{1,i}=1\), the sums of positive and negative absolute contributions at \(H_0\) are both \(L/2\) for \(L=\sum_i |c_i|T_{0,i}\). The ratio interval gives \(1\le (r_+-r_-)L/2\). Equality is achieved by using the \(AD\) and \(BC\) rays with opposite coefficients, normalized by their negative-instance totals. Thus even the best signed linear calibration on these two inputs has \(L=2/(r_+-r_-)=\Theta(2^n)\). Obtaining an unrestricted procedure for the original precoloring problem or the planar SAT family remains open.

A second family rotates the unknown disk between two strips. It has exponentially close counts even with three cap pins and an exponential query cost for sampling complete exterior colors. [Three pins and exterior samples](three-pins-and-exterior-samples-on-an-opaque-four-cycle.md)

## Reproduction

The checker tested 8,652 cap profiles, 8,646 common rational answers and 30 multi-copy thresholds. It enumerated six primal profiles directly and performed 120 contractions of the physical cubic coloring tensors, including one- and two-pin counts. The complete single-copy words passed all 2,288,294,784 numbered native rows. Sixteen connected multi-copy graphs with 10,656 physical vertices in total reproduced the product normalization, 40 single-copy replacements and the upper ratio at both tested powers. A mixed two-copy coloring gave zero loss across 3,683,012,376 numbered rows. [Primal joins and physical ray graphs](../experiments/adaptive_caps_for_opposite_four_cycle_precolors.py) · [Numerical and original-word checks](../experiments/check_adaptive_caps_for_opposite_four_cycle_precolors.py)
