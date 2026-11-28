# Planar parity joins on the physical XOR path

On the unmodified connected 24-copy XOR path, impose equality on each consecutive pair of path-edge parities. In the other round use one ternary parity equation at each vertex of a supplied plane cubic graph. Its incidences use the two ends of the matched pairs. At fixed admissible compiler strengths there is a growing family on which drawing the homogeneous weighted planar join and then using the **exact physical conditional** has exponential full relative second moment. The minimum join has linear size and the graph contains a growing square grid minor. The failure holds for every choice of mixture weights between the two homogeneous sectors. It concerns the edge-label proposal, so it also applies to every other completion of those labels. [Two observation rounds](two-rounds-of-observations-on-the-physical-xor-path.md) · [Complete physical conditional at specified parities](observing-the-parity-of-the-physical-xor-outputs.md)

## Drawing the planar reference

Write \(E\) for the contracted graph edges, \(T\) for the vertices prescribing odd parity, and \(z_e\) for the common bit of the two matched physical parities. The support is exactly \(\partial z=T\) over \(\mathbb F_2\). For a connected graph it is nonempty precisely when \(|T|\) is even. A bottom-up spanning-tree sweep constructs one join \(F\). In the unsigned homogeneous chart \(b\), let \(p_0=\lambda/(1+\lambda)\), \(p_1=2\lambda/(1+\lambda)^2\), and \(G_b(s)=[1+(-1)^s(1-2p_b)^{24}]/2\). Summing the parents leaves independent path-edge parities. Each graph edge contributes \(a_e(s)=G_b(s)^2\). The chart's unnormalized mass is its full homogeneous prefactor \(E_b\) times
\[
                     Z_T(a)=\sum_{\partial z=T}\prod_{e\in E}a_e(z_e).
\]
The same sum with two possibly different entries multiplied at each matched edge works after exposing the parents, the selectors and the left colors of the marked-spacer expansion. At a complete physical exterior the two entries instead come from the independent conditional outputs on each path edge. [Homogeneous path weights](sat-from-affine-observations-on-the-physical-xor-path.md#physical-weights-of-complete-syndromes) · [Conditional output law](conditioning-the-physical-xor-path-on-coupled-parities.md#the-conditional-output-law)

Replace each cubic vertex by a triangle with one terminal per incident edge in the given cyclic order. Put the external connector of \(e\) in a perfect matching exactly when \(z_e=F_e\). Since \(z\oplus F\) is even, one or three of the three terminals are externally matched, with a unique internal completion in either case. For positive entries set the connector weight to \(a_e(F_e)/a_e(1-F_e)\), all triangle weights to one, and multiply the matching sum by \(\prod_e a_e(1-F_e)\). Zero entries force edge values or give zero mass. This also handles parallel edges and loops with their two distinct incidences.

Orient each bounded face oddly along its boundary walk by processing a dual spanning tree from its leaves. Any alternating cycle in two perfect matchings surrounds an even number of strictly interior vertices. Summing the bounded-face parities inside it and using Euler's formula gives odd orientation around that cycle. Thus all perfect matchings have the same Pfaffian sign. After clearing denominators, an integer skew determinant and its exact square root give the positive sum. A zero connector weight forbids it. Forcing a connector deletes the competing internal triangle edges incident at its two terminals. These restrictions retain the common sign and permit sampling one pinned bit at a time by exact partition ratios. Rational arithmetic has polynomial bit length by the determinant bound. The default phase probabilities in the implementation are proportional to \(E_b Z_T(a_b)\). The final step samples all named Booleans and colors at the resulting complete path syndrome. [Schraudolph and Kamenetsky, expanded graphs and exact planar inference](https://arxiv.org/abs/0810.4401) · [Printed entry point and planar sampler](../experiments/planar_physical_parity_joins.py)

## An extensive set of odd vertices

Replace each vertex of an \(s\) by \(s\) square grid by a four-cycle of ports in compass order. Subdivide every link between two grid vertices once. From each subdivision site run a bridge to a fresh four-cycle. The other three vertices of this new cycle and any unused boundary ports each receive a private bridge to a copy of \(K_4\) with one edge subdivided at the attachment. This gives a connected simple plane cubic graph. Contracting the original port cycles and links exhibits the grid minor. With \(g=2s(s-1)\) attached squares the graph has \(\Theta(g)\) edges. Its physical path has \(2|E|\) edges.

Charge all four vertices of each attached square and no others. Each bridge incident to a square is forced to zero by the parity sum on either side. A square must therefore take one of its two alternating matchings. One can choose an orientation independently on every square and choose zero elsewhere. The minimum join size is exactly \(2g\). Conditional on all other edge labels, each orientation has likelihood \(1/2\) in **both** homogeneous charts. Both matchings assign odd parity to exactly four of the eight path edges. In particular any mixture of the charts gives independent fair orientations.

## A change of physical order that prices a failed control

Use an originally admissible fixed repetition \(a\), with \(0<\lambda\le2^{-96}\). Choose integer \(J=K\) sufficiently large, then keep these strengths fixed as \(s\) grows. The selector expansion \(h\ge2/5\), work degree five and the original spacer conditions permit this choice. There are at least \(7aJ N\) existing selector-equality letters for \(N\) selectors of square side at least eight. Each output copy uses \(21a\) work letters with five selector sites of its own. Including the parent and reward pins still uses at most \(7aN\) nonprobe work letters. There is enough space to follow every occurrence of every work control by an existing ordinary equality letter and to isolate the probe and its demand in the surplus. These equality letters are true in either homogeneous chart. [Original compiler conditions](interior-selector-marginal.md) · [Literal equality count](physical-xor-tables-with-the-parents-supplied.md#weighted-incidence-at-the-original-strengths)

Designate one of the two orientations on each square as \(+\). Mark its two opposite graph edges, both path edges of each matched pair and all 24 output copies on each such path edge. For **each** of a marked copy's 21 controls, replace the local order \(c,1,c,1\) on its first two repeats and their two buffers by \(c,c,1,1\). The ones here denote actual equality letters. The construction permutes the same labeled private edges and retains all other occurrences. The preceding work run ends in a buffer. The demand lies outside these switches.

After the right-color summation a spacer contributes \(1+\theta f\), where \(\theta=3/(1024^{K+1}-1)\). At homogeneous selectors and fixed Boolean work words let \(h(c,d)\) be the expected singleton factor \(f\) between consecutive ordinary controls \(c,d\). A false first control gives \(h(0,d)=1/3\). The left-color laws of a true and false ordinary letter are proportional to \((1,2,2)\) and \((A+1,2A,2A)\), respectively, for \(A=341\). Thus \(h(1,1)=9/25\) and \(h(1,0)=(9A+1)/(5(5A+1))\). The change in the sum of singleton coefficients is exactly
\[
 h(c,c)+h(1,1)-h(c,1)-h(1,c)=d\,{\bf1}[c=0],
 \qquad d=\frac{4}{25(5A+1)}=\frac{2}{21325}.
\]
The unswitched work contribution is a constant plus a common coefficient times the total number of false repetitions. This follows by counting \(h(1,c)+h(c,1)-2h(1,1)\) once per repetition. All buffers and the isolated demand contribute the same terms in the two orientations. [Right-color elimination](obtaining-the-physical-parents-on-the-printed-xor-path.md#the-right-endpoint-gives-an-extra-spacer-step)

At fixed parents and homogeneous phase, the unnormalized gate-summed weights are proportional to sums of \(\lambda^V\), where \(V\) counts the false native controls. The conditional mean difference \(V_{\rm odd}-V_{\rm even}\) on one 24-copy path edge is
\[
 \gamma_b=\lambda\,\partial_\lambda\log\frac{G_b(1)}{G_b(0)}
 =\frac{96\lambda p_b'(1-2p_b)^{23}}{1-(1-2p_b)^{48}}>\tfrac12 .
\]
Indeed \(1-(1-2p)^{48}\le96p\), \(\lambda p_b'/p_b\ge(1-\lambda)/(1+\lambda)\), and \((1-2p_b)^{23}\ge1-92\lambda\). Complementing all 24 preferred outputs preserves their parity, so these statements hold for every parent setting. Parents have the same reference law after either observation. When one square is reversed the total reference mean of all unswitched losses agrees, because four path edges change each way. In the marked set four edges change from even to odd. The difference of the singleton spacer contributions to the log odds favoring \(+\) is exactly \(4d\theta\gamma_b\) in each chart, for every possible choice of the remote parities.

## Uniform error after the other parities are fixed

Use the positive gas at each complete syndrome. Its host consists of minority selectors and opened spacers. Connected components with activities \(w(C)\) exclude touching components. The pointwise bound summed over the same permitted work words gives site rates \(\xi=\lambda^{2J/5-5}\) per selector and \(\theta\) per spacer, with the usual half-selector component cap. For \(J\) a multiple of five the fixed-syndrome neighborhood count gives the uniform closed-neighborhood rate
\[
 \zeta\le1204\xi+\{8072a+\max[2016a,(32J+1010)a+2]\}\theta .
\]
Only a physical component touching the work zones of the eight changed path edges can read a changed parity. Even a component reading a shared parent elsewhere has the same normalized activity outside these zones, since the untouched path-edge parity likelihood is parent-independent. Their union \(D\) has total site rate at most \(960\xi+8064a\theta\). [Fixed-syndrome host, caps and activity bound](observing-the-parity-of-the-physical-xor-outputs.md#summing-the-marked-physical-table)

Here is a local estimate on any induced host \(H\). Write \(r_v\) for its site rates and \(Z(H)\) for its gas sum. If \(\zeta\le1/16\), then
\[
 \left|\log\frac{Z(H)}{Z(H-v)}-w(\{v\})\right|\le6\,r_v\zeta .
\]
The total product envelope of connected size-\(j\) sets through \(v\) is at most \(r_v(4\zeta)^{j-1}\) by rooted ordered trees. In the insertion ratio, each occupied component contributes its activity times the vacancy probability of its other vertices and neighbors in \(H-v\). Deleting an occupied component bounds its probability by its activity. The sum from nonsingletons is at most \(4r_v\zeta/(1-4\zeta)\). The singleton vacancy probability is at least \(1-\zeta/(1-4\zeta)\) by the union bound over its neighbors. For \(x=Z(H)/Z(H-v)-1\) we have \(0\le x\le r_v/(1-4\zeta)\). The two bounds and \(x-x^2/2\le\log(1+x)\le x\) give the display. [Rooted-set count](physical-xor-tables-with-the-parents-supplied.md#weighted-incidence-at-the-original-strengths)

Delete all of \(D\) in one order in both ensembles. The two remaining normalized gases are identical. Telescoping the local estimate bounds the error in their log ratio by \(12\zeta(960\xi+8064a\theta)\) after all singleton terms are included. The difference in singleton selector contributions costs at most \(960\xi\). Passing to the canonical majority in each chart adds at most \(4\,2^{-N}\) to the absolute log-odds error, since at each fixed syndrome its discarded gas sum is at most \(2^{-N}\) times its own empty term. This estimate holds even when that syndrome is exponentially rare.

For any allowed \(a\), take \(J=K\) through multiples of five. Then \(\xi/\theta\to0\), \(\zeta\to0\), and
\[
        960\xi+12\zeta(960\xi+8064a\theta)<d\theta/2
\]
at all sufficiently large fixed choices. The original bridge inequalities hold since their exponents are \(O(aJ)\) and \(3/(1024^K-1)\) decays exponentially. Fix such a choice. At all sufficiently large graph sizes \(4\,2^{-N}<d\theta/2\). The **actual** log odds of \(+\) are then at least \(d\theta\) in each canonical sector, uniformly over every feasible word outside the square. Summing the two sector masses preserves the lower bound. This proof gives an explicit parameter test for the obstructing layouts.

## Full second moment

Let \(\delta=(1+\exp(-d\theta))^{-1}-1/2>0\). Even after conditioning on just the earlier orientations, each next physical \(+\) probability is at least \(1/2+\delta\) by conditional expectation. The exponential-moment bound for Bernoulli variables, applied successively, gives physical probability at least \(1-\exp(-g\delta^2/2)\) for the event with at least \(g(1/2+\delta/2)\) positive orientations. Under either homogeneous join chart, or any mixture, that event has probability at most \(\exp(-g\delta^2/2)\). For the full physical target \(P\) and a proposal \(Q\) with this label law, Cauchy–Schwarz on the event gives
\[
          \sum_x \frac{P(x)^2}{Q(x)}
              \ \ge\ (1-e^{-g\delta^2/2})^2 e^{g\delta^2/2}.
\]
With the exact physical completion the full moment equals the moment on the join labels. The rate here is a fixed positive number for the selected strengths. It can be very small. The all-even boundary on this same graph admits the exact sparse-table sampler in every private order. The calculation isolates the physical correction that a join sampler would have to incorporate at nonempty extensive boundary. [All-even and pinned-default cases](overlapping-parity-exclusions-on-the-physical-xor-path.md)

## Finite checks

The checker compares 180 weighted pinned Pfaffians with direct join sums, including nonempty boundaries, parallel edges and loops. It checks 80 minimum join words on growing grids through 5,076 graph edges, 32 literal switched-ring traces, 448 induced-host insertions and 48 native odd/even loss differences. A dispersed and renamed 24-copy path gives 29,985 actual private letters, 1,008 grouped pairs and eight marked contractions. Independent literal transfer on a six-edge, two-copy miniature gives all four allowed physical join masses and full moment \(1+6.06665\cdot10^{-34}\), with two complete draws. The miniature uses short repetitions and pinned parents. The lower bound above uses free parents and fixed original strengths. [Executable checks](../experiments/check_planar_physical_parity_joins.py)

    python3 -B experiments/check_planar_physical_parity_joins.py
