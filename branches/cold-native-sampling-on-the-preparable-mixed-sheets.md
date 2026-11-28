# Cold native sampling on the mixed sheets with touching exterior rows

The same connected degree-24 scopes can support the warm loss-record circuit and an exact classical sampler at the native cold activity \(t=2^{-256}\). Take the positive-density packing of paired fifteen-site stars, with the original exterior binary rows that meet at an outside site. Arbitrarily sign every ordinary clause, each star center and every private XOR. Require consistency only of the core XORs outside the stars. On the expanding cores specified below, the sampler returns every named spin in expected polynomial bit time. A deterministic algorithm encloses the absolute native partition to relative error \(\epsilon\) in time polynomial in the printed size and \(1/\epsilon\). Both algorithms also accept **arbitrary simultaneous pins on the private leaves**. The four core reference words can have exponentially different weights. [Warm circuit and scope construction](preparing-warm-records-with-touching-exterior-rows.md) · [Cold expansion of the unmodified core](sampling-the-cold-native-xor-phases.md)

## The original leaf sums and the four candidates

Write \(n\) for the number of core bits, \(r=8n\) for the number of original core triples and \(s\) for the number of star centers. Each star keeps its center XOR and replaces three disjoint core XOR arms by one ordinary clause each. A second ordinary clause at each arm uses one host in that arm and two private leaf bits. The other private rows are XORs on one core host and two private bits. There are \(r/16\) distinct hosts in all. Read each XOR from its four printed corners. The crossing center distinguishes the core arm in each ordinary pair. Its mate supplies the two leaf names. Each intact private XOR has two private names of degree one. At fixed core \(x\), all private pairs are independent.

With every leaf free, the exact core mass is
\[
 W(x)=t^{V_E(x)+V_B(x)+A(x)}
       [2(1+t)]^{r/16-3s}\,4^{3s-d(x)}(3+t)^{d(x)}.                \tag{1}
\]
Here \(V_E,V_B\) count failed exterior core and center equations, \(A\) counts false ordinary core arms, and \(d\) counts ordinary private clauses whose host literal is false. An XOR leaf has two choices of each parity. An exposed ordinary pair has three satisfying choices and one failed corner. When its host is true, all four leaf pairs pass. For example, forbid the arm corner of one selected exterior solution on every arm. That solution incurs all three arm losses per star, while the three other class phases incur none. Even the largest ordinary leaf prefactor ratio leaves the selected core mass at most \([4t/(3+t)]^{3s}\) times the mass at each of those words. These are sums over actual printed configurations. A free private XOR or OR contributes zero to the minimum loss at its host.

For pinned leaf bits restrict each four-entry list to the allowed choices. Every single pair mass changes by a factor at most \(1/t\) when its host flips, by pairing the same allowed leaf values. Its minimum loss changes by at most one. The implementation groups these sums without expanding the cube. A fully pinned pair can induce a unit cost. An exposed unpinned OR gives the relative factor \((3+t)/4\). With one end pinned and its false corner still possible the factor is \((1+t)/2\). A private XOR with either end free has a host-independent sum. [Literal parser, conditional weights and sampler](../experiments/cold_samples_on_mixed_warm_stars.py)

Let \(D\) be the unsigned matrix of original core triples, recovered by reinstating the three arm scopes per star. Let \(E\) consist of the surviving core XOR rows outside the centers. The tripartite core has equal classes, and \(G\) contains the four even class flips. On the growing ensemble one has simultaneously
\[
 |Dz|\ge (14/3)\min_{g\in G}|z+g|\qquad\text{for every }z.          \tag{2}
\]
Distance and row norms here are Hamming weights. A tip of a star lies in the center and one arm. The remaining arm sites lie in a single deleted row. Distinct stars have disjoint core supports. Thus for any nearest representative \(S\),
\[
 |E1_S|\ge |D1_S|-2|S|\ge(8/3)|S|.
\]
Every class flip annihilates \(E\). These inequalities give \(\ker E=G\), so signed elimination on the actual exterior recovers exactly four solutions. The computation requires neither a planted assignment nor guessed private values. The centers in this paragraph are the four *core words*. The center equation of a star retains its given sign, even when all four words violate it. [Proof of (2) on the regular ensemble](sampling-the-cold-native-xor-phases.md#soundness-at-every-distance)

Fix one recovered word \(c\) and let \(S\) give a deviation for which \(c\) is nearest. At most \(|S|\) center equations and \(|S|\) ordinary arms can improve. Their individual supports are disjoint within each of the two groups. The free ordinary leaf sums can gain at most \((4/3)^{|S|}\). Consequently
\[
          W(c+1_S)/W(c)\le (4/3)^{|S|} t^{(2/3)|S|}
                        \le 2^{-128|S|}.                             \tag{3}
\]
The minimum over all private bits increases by at least \(2|S|/3\) from the nearest word. This free-leaf conclusion uses (2) alone.

## Uniformity over private leaf boundaries

Choose any sufficiently small fixed positive packing density with \(s\le n/1024\). The warm construction permits this choice. With probability tending to one in the same original balanced-partition ensemble, every set of \(1\le k\le n/64\) core bits has \(|D1_S|\ge6k\). To see this, if fewer than \(6k\) rows have odd intersection, at most \(15k\) rows are touched, since twice the number touched is at most \(24k+|D1_S|\). For fixed selected bits in each color, their row slots are sampled without replacement from \(r=8n\) labels. The probability that all slots land in a given \(15k\)-set is at most \((15k/r)^{24k}\). The union bound over sites and rows is at most
\[
 {n\choose k}{8n\choose 15k}(15k/(8n))^{24k}
 \le \left[e^{16}(15/8)^9(k/n)^8\right]^k.                         \tag{4}
\]
At \(k/n=1/64\) the bracket is below \(10^{-4}\). Up to \(\sqrt n\) it tends uniformly to zero, and the remaining geometric tail tends to zero. This event and (2) hold with high probability before selecting stars. They can be intersected with the clean connected cores and the warm spacing and rank events in the paired-star construction. In particular the warm and cold results apply on the *same* growing native sheets with a positive density of actual touching exterior pairs.

For \(k\le n/64\), losing at most \(2k\) original odd rows leaves \(4k\) exterior failures. Changed center signs and ordinary arms can recover at most \(2k\). Every possible pinned leaf boundary together can recover at most another \(k\), because the private hosts are distinct. For \(k>n/64\) the deleted rows number only \(4s\) in total. All signed center and ordinary arm savings combined are at most \(4s\) again. Equation (2) leaves exponent at least \((14/3)k-8s-k\ge(19/6)k\). Under either size bound, if \(W_p\) is the absolute pin-compatible core mass,
\[
 W_p(c+1_S)/W_p(c)\le t^{|S|}.
\]
The same exponent bound holds for the change in minimum pin-compatible loss, by using the single-host minimum comparison. This prices even contradictory pins on different leaves with a common global core phase.

A direct, sign-independent finite test also uses only the recovered scopes. For each nonzero nearest \(S\), subtract from \(|E1_S|\) the number of odd center equations, the number of touched arm scopes, and the number of private hosts in \(S\). A minimum ratio to \(|S|\) of at least \(1/2\) certifies the \(2^{-128|S|}\) bound simultaneously for all pins and signs under consideration. The checker enumerates this ratio on the finite expanding fixture. Equations (2) and (4) establish the growing-family guarantee probabilistically over its unsigned construction. Exhaustive certification of an arbitrary supplied large matrix is outside the runtime of the promised sampler.

## Weighting the four phases and completing a draw

Join two core bits if they occur in a common original core triple. Its maximum degree is at most 48. In the chart at \(c\), use connected components \(C\) with activity
\[
 w_c(C)={W_p(c+1_C)\over W_p(c)}
       {\bf1}\{2|C\cap g|\le |g|\ \text{for every }g\in G\}.
\]
The allowed-support condition is hereditary. Distinct nonadjacent components touch disjoint core factors, including the unary factors from the leaves. Their product gives the true relative core mass. Equations (3) or (4) and the ensuing large-set estimate give the component envelope \(2^{-128|C|}\). Let \(Z_c\) be the sum of this component gas. Use the certified insertion-ratio coin to choose \(c\) proportionally to **\(W_p(c)Z_c\)**. Draw the gas at that chart by the bounded-degree perfect sampler. Keep the outcome when \(c\) is the first nearest recovered word in public order. Every core word occurs once in the accepted union, with its true mass. Each chart has \(Z_c\ge1\). Since two distinct recovered words differ on \(2n/3\) sites, rejection requires at least \(n/3\) changed sites and has probability at most \(2^n2^{-128n/3}\le 2^{-40n}\). These estimates are uniform in the four rational prefactors, including under exponentially unequal phase masses. Finally sample the allowed corner at each private pair from its exact local table. The resulting complete native proposal has relative second moment one. [Exact chart coin and its expected bit cost](exact-chart-choice-from-small-insertion-ratios.md) · [Perfect bounded-degree gas sampler](perfect-passive-sampling-on-the-signed-expander.md)

The same insertion ratios bound every \(Z_c\) deterministically. Sum their two endpoints with prefactors \(W_p(c)\) and multiply the lower endpoint by \(1-2^{-40n}\). Using per-ratio error at most \(\epsilon/(16n)\) gives an interval of relative width at most \(\epsilon\) when \(\epsilon\ge8\cdot2^{-40n}\). At smaller tolerances enumerating all core words costs polynomial time in \(1/\epsilon\). Native ground loss and its multiplicity are simpler. Evaluate the minimum of each pair table at the four core words, and sum the matching private multiplicities at precisely the lowest of these four. Every other word has strictly larger minimum than its nearest word.

With all leaves free the actual printed length is \(m=4(r+r/16)-18s\). We have \(3s\le r/16\). Taking any exterior solution and minimizing over its leaves incurs at most \(4s<m/16\) failures. If \(b\) center equations are inconsistent with that exterior coset, averaging over the four words gives the sharper bound \(b+\lfloor3s/4\rfloor\). Each arm has one site from each class, and its forbidden corner can be met by at most one of the four core words. Thus this class includes satisfiable and unsatisfiable native inputs, all with a passing word at the usual printed tolerance. The warm construction's far-NO examples sign exterior rows inconsistently. Conditional cold generation for all those signings remains open.

## Literal checks

On two warm-certified eighteen-site inputs with a real touching pair, the check processes 622,592 pin-compatible terms and 49,152 exact fixed-core comparisons across the two temperatures \(1/2\) and \(2^{-256}\), with thirty complete conditional draws. These fixtures have low degree and extra core freedoms. A separate 406-clause expanding core fixture has fifteen core sites, six true private pairs, original homogeneous ratio \(40/7\) and direct all-pin retained ratio \(29/7\). Its warm spacing condition is unnecessary for the cold calculation. On its three sign and pin controls the native minima and multiplicities are \((0,864),(1,864),(1,12)\). All 98,304 nearest-chart decompositions, six absolute count intervals and 24 complete cold draws were checked. The growing-family simultaneous claim uses the regular-core proof above. [Reproducible exact checks](../experiments/check_cold_samples_on_mixed_warm_stars.py)

    python3 -Bu experiments/check_cold_samples_on_mixed_warm_stars.py
