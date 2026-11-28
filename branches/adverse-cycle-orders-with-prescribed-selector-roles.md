# Deterministic adverse orders for every supplied cycle-role allocation

On the connected zero-sign equality cycle, fix **any legal supplied allocation** of all raw pin and clause selectors on the square selector expander, including the measured selector. Fix any originally permitted \(a,J,K\). A deterministic polynomial-time algorithm changes only the order of the original private edges. For its one printed order, every law uniform at fixed wall and ones counts has full physical relative importance second moment \(\exp(\Omega(n))\), even with arbitrary calibrated weights and exact completion. The constants are uniform over the supplied allocations at these strengths.

This same order gives \(\exp(\Omega_\ell(n))\) for every fixed cyclic pattern length \(\ell\). Uniformly through \(\ell\le\ln n/[12\ln(1/e_0)]\), where \(e_0=[1+(342/341)^{21a}]^{-1}\), it gives \(\exp(\Omega(\sqrt n/\log n))\). The new ingredient is packing a short path between two preassigned pin selectors whose raw sites lie in distant intervals, then shielding the remaining gate hosts wherever the input put them. An eligible test can have many disconnected selector components. [Earlier proof with chosen selector roles](a-deterministic-cycle-layout-at-every-original-strength.md) · [Randomized order for supplied roles through a longer pattern range](generating-adverse-orders-on-the-physical-cycle.md)

## Reaching pin selectors across two raw intervals

Write \(N=\lceil\sqrt{3n}\rceil^2\). Each raw site \(x\) has a set \(H(x)\) of five supplied hosts, its pin and the four distinct clauses on its two incident raw edges. For every selector set \(F\), **at most \(2|F|\) raw sites** have \(H(x)\cap F\ne\varnothing\). A pin hosts one site and a clause involves the two endpoints of its raw edge, independently of its direction or the choice of repeated tail literal. Padding sites host neither role.

Take candidate centers every third position in the disjoint raw intervals \([\lfloor in/32\rfloor,\lfloor(i+2)n/32\rfloor)\), for \(i=1,5,9\). Each of the three lanes has at least \(N/256\) candidates for all sufficiently large \(n\). Use \([\lfloor n/2\rfloor,n)\) for potential donor bits. Each center lane is at cyclic distance \(\Omega(n)\) from the others and from the donor interval.

In the degree-eight Margulis–Gabber–Galil selector graph any set of size at most \(N/2\) has at least \(2|S|/5\) exiting edges with multiplicities. This follows from the bound \(5\sqrt2\) on the second adjacency eigenvalue before loops are omitted, by applying the spectral gap to the centered indicator. Loops never contribute an exiting edge. Thus a closed neighborhood grows by a factor at least \(21/20\) while below half, counting distinct vertices via the maximum degree eight. [Margulis–Gabber–Galil spectral bound](https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html) · [Centered-indicator calculation](passive-escape-on-a-signed-expander.md#a-regular-bipartite-source-with-an-exact-loss-profile)

Suppose a previously reserved set \(F\) of at most \(N/20480\) vertices must be avoided. Restrict each of the first two lanes to centers whose five roles avoid \(F\). The associated pin sets each have at least \(N/512\) distinct sites by the pullback bound. Take their neighborhoods in the **punctured** selector graph, which deletes \(F\). Starting at one such pin set, its ball sizes satisfy
\[
  |B_{i+1}|\ge(21/20)|B_i|-|F|
       \quad\text{while } |B_i|\le N/2.
\]
If the ball stays below half, iteration gives \(|B_i|\ge(21/20)^i(|B_0|-20|F|)+20|F|\). Since \(21^{128}>512\cdot20^{128}\) and \(|B_0|-20|F|\ge N/1024\), both balls exceed half by radius 128. They intersect. A deterministic multi-source breadth-first search in the punctured graph therefore finds centers \(X,Y\) in the first and second lanes with a pin-to-pin path of length at most \(d=256\). Sorted indices settle every tie. The entire path and every role of \(X,Y\) avoid \(F\).

## Packing all preassigned roles and available donors

For the joined pair take the seed \(S_1=H(X)\cup H(Y)\cup\{\text{vertices of the pin path}\}\). Its size is at most \(b=d+9=265\). Take \(S_2=H(Z)\) for a third-lane center \(Z\). With \(r\) fixed below, require \(S_2\) to avoid \(F\) and the closed distance-\((2r+2)\) neighborhood of \(S_1\). The same two-to-one pullback ensures a choice if these forbidden vertices together number at most \(N/20480\). Write \(V_i=B_r(S_i)\), the union of the balls about all its hosts. Neither the seed nor its neighborhood must be connected. Their separation keeps the two enlarged neighborhoods, including their one-step outer layers, disjoint.

Initialize \(F\) with the distance-\((2r+2)\) ball about the designated probe selector. After admitting a triple add both of its seeds' distance-\((2r+2)\) neighborhoods to \(F\). At each step test whether the second half of the raw cycle has enough donor bits whose **supplied pin selectors** lie outside the union of every proposed or accepted \(V_i\). For a patch \(V_i\), reserve
\[
        [a(7+16J)|V_i|+1]\lceil L/a\rceil
\]
such bits. All donors are distinct. One of their *other* roles may be in an interior since donor raw values are observed in each test. Their pin copies must be available for placement as true buffers. Postpone assigning the actual donors until packing ends, then use the first admissible sites in raw order.

There are linearly many accepted triples uniformly over the input placements. Write \(B_t=1+8+\cdots+8^t\) for the tree upper bound and \(d_*=[a(7+16J)bB_r+1]\lceil L/a\rceil\). After \(t\) triples the bound \((1+2bt+b)B_{2r+2}\) covers \(F\) even including the trial pair's extra forbidden neighborhood. At most \(2(t+1)b B_r\) donor sites can be lost because their pin host is in an interior, by injectivity of the pin allocation. At most \(2(t+1)d_*\) donors are required. For instance, for sufficiently large \(n\) the first \(\lfloor c n\rfloor\) requests all succeed with
\[
     c=\min\left\{\frac{1}{2^{20}bB_{2r+2}},\
                    \frac{1}{16(d_*+bB_r)}\right\}>0 .
\]
The algorithm can continue until its first failed request. Every potential later tested center has all five roles outside the earlier interiors. Conversely the new interiors avoid the earlier seeds, so observing or summing other centers never introduces an unlisted dependence inside a tested pair.

Use the same private-edge emission rule as in the chosen-role proof. List all work, reward and crossing or internal equality copies hosted in each \(V_i\), including the selector-free tail of every hosted gate. Insert \(\lceil L/a\rceil\) whole donor pins before, between and after consecutive entries. Print the remaining copies and the shifted probe last. The prescribed roles are read-only input. The algorithm uses at most a linear number of bounded-degree searches per raw site and prints exactly the given multiplicities. [Executable order for supplied roles](../experiments/supplied_cycle_role_order.py)

## Why every component of a seed is exchanged

Condition the full law on active selector majority and on a raw exterior in which the three centers' raw neighbors are one and their reserved donors are zero. Reveal any prefix of earlier triples. In the two tested neighborhoods replace the donated true runs by their Perron projection, keeping all other physical factors. The resulting scalar clause penalty \(k\) belongs to \([\lambda/2,2\lambda]\), for the original \(\lambda=(2559/2560)^a\). Wire all selectors outside these two interiors to one in the comparison law. This wired law splits between \((X,Y)\) and \(Z\). Its \(X,Z\) covariance is zero. Every raw gate depending on a tested center is hosted in the correct seed, including gates far from its pin. A gate shared by two consecutive raw sites sees an observed value at the other site.

The wired Boolean law after gate and reward summation is attractive with uniform one-site floor \(\epsilon=[1+(4/\lambda)^{8J+6}]^{-1}\). The scalar pin has edge cross odds \(k^{-1}\), each selector equality at least \(k^{-2J}\), and each nonconstant attractive raw-to-gate-selector interaction has odds \((1+k^2)/(2k)\). These are all at least two. A free center's other gate terms are unaries. The supplied pin path, together with its two raw pin edges, has length at most \(d+2\). Its internal selectors may themselves host incident raw gates, creating chords. Use a shortest path between the raw endpoints in the induced graph of positive couplings on those path vertices. It has no chord and its length is at most \(d+2\). Conditioning on every other free site leaves a binary chain. Across each edge the difference in forward one-probabilities is at least \(\epsilon^2\), including its integrated suffix. Removing the conditioning adds a nonnegative covariance by attractive monotonicity and positive association. Hence
\[
          \operatorname{Cov}_{\rm wired}(X,Y)\ge
          \Gamma=\epsilon^{2(d+2)+1}(1-\epsilon)>0 .
\]
This reasoning is uniform in all further raw observations and in the shape of the disconnected seed. [Local gate law, path inequality and one-site floor](a-deterministic-cycle-layout-at-every-original-strength.md#what-the-three-physical-center-bits-remember)

For the two replicas, one replaced physical and one wired, take **every connected component \(A\) of each seed separately**. Grow its connected component \(U_A\) in the union of \(A\) and the zero-selector sets of the two replicas on the entire selector graph. Exchange all selectors in \(\bigcup_A U_A\), their hosted auxiliaries and all three raw values. It is sufficient that each \(U_A\) stay within its designated \(V_i\) and that the first replica have fewer than \(N/4\) zeros outside the two interiors. The \(U_A\)'s for components of the same seed may merge or touch. Every neighbor of their union that is outside the union has selector one in both replicas, since any adjacent zero would have been grown into the component containing its neighbor. All factors involving a moved raw value transfer with their hosts. The whole union is invariant under the exchange and the first replica retains active majority when \(|V_1|+|V_2|<N/4\). The operation is thus a weight-preserving involution. Exchanging only the connected path between the pins can leave a changed gate in the original replica.

Here are quantitative choices. Put \(q=2\lambda,\ D=a(7+16J)bB_r\). Under raw observations, deleting a specified union of whole minority selector components costs at most \(q^j\) for \(j\) deleted sites in either the original physical or wired chart. Let \(\eta\) be the logarithmic weight error of replacing the two lists' at most \(2(D+1)\) runs. A connected set of \(j\) vertices containing a specified seed root has at most \(8^{2(j-1)}\) possibilities. Its two zero masks have at most \(4^j\) descriptions and total size at least \(j-|A|\). Summing the escape probabilities of the at most \(2b\) components gives
\[
    2b e^{2\eta} q^{-b}\sum_{j\ge r+1}(256q)^j .
\]
The majority exception has probability at most \(e^{2\eta}2^Nq^{N/4}\). The original conditional law and its replaced law have total variation distance at most \(e^{2\eta}-1\). These comparisons use the component deletion **before** physical transfer replacement, which costs the density comparison just once per replica probability. [Run replacement and replica bounds](a-deterministic-cycle-layout-at-every-original-strength.md#a-simultaneous-exchange-through-both-selector-neighborhoods)

Take \(r\ge b\) with \(2b q^{-b}(256q)^{r+1}/(1-256q)<\Gamma/1000\), then \(10\,2^{-L}<\Gamma/[10000(D+1)]\). The per-run entrywise error is at most \(10\,2^{-L}\), giving \(\eta\le\Gamma/2500\). For sufficiently large \(n\) these bounds give total variation less than \(\Gamma/20\) between the actual conditional physical triple and its wired reference. Binary covariance changes by at most three times total variation. In particular
\[
       \operatorname{Cov}(X,Y)-\operatorname{Cov}(X,Z)\ge\Gamma/2
 \tag{1}
\]
in the actual active-majority chart at every eligible exterior and prefix. The implementation selects conservative integers from dyadic bounds on \(\lambda\). At \(a=2{,}000{,}000,\ J=16\) these give \(r=140{,}799,\ L=108{,}912{,}318\). The positive asymptotic density can therefore be very small.

## Histogram symmetry and growing windows

With immediate neighbors one, permuting the three center values preserves both wall and ones counts regardless of their old values. Each proposal triple law is exchangeable even after previous triples are revealed and future ones are summed. Its two covariances in (1) are equal. Their difference separates the physical and proposal conditional triples in total variation by at least \(\Gamma/12\).

For cyclic windows of length \(\ell\), put \(s=\max(1,\ell-1)\). Greedily take triples whose centers are all more than \(2s\) raw sites from the centers already retained. Each choice removes at most \(3(4s+1)\) triples, by counting the distinct raw positions in its three distance-\(2s\) intervals. For \(s=O(\log n)\) the three centers of a single triple remain at mutual distance \(\Omega(n)\), and the collars miss the donor interval. Thus at least \(c n/[3(4s+1)]\) triples can be used up to the integer rounding. When all these \(s\)-collars are one, every permutation preserves the cyclic window histogram, including windows across the indexing origin. The same conditional symmetry follows.

Each prescribed raw bit has conditional probability at least \(e_0\) of taking its requested value in the active-majority chart. All retained collar and donor sets are disjoint. Each test is eligible with probability at least \(b_s=e_0^{6s+2d_*}\) given previous tests' exterior patterns. The binomial lower tail, the per-eligible-triple affinity bound \(\sqrt{1-(\Gamma/12)^2}\), and backwards summation of square-root densities give full moment at least a positive constant times \(\exp(c' b_s n/(s+1))\). This uses active-majority target mass at least \(31/32\) and permits arbitrary conditional completion. For wall/ones use immediate neighbors. For the stated growing lengths \(e_0^{6s}\ge n^{-1/2}\). This proves all three bounds while keeping every supplied selector role. A cross-arc refinement gives exponential cost for this deterministic order and for ordinary shuffling with exponentially high probability through \(\lfloor\log_2 n\rfloor-B\). [Logarithmic threshold](the-logarithmic-histogram-threshold-under-uniform-shuffling.md) [Affinity and full-moment calculation](a-deterministic-cycle-layout-at-every-original-strength.md#the-histogram-cannot-distinguish-the-three-locations)

Four supplied allocations on \(n=4096\), including pin lanes placed at opposite ends of a selector-distance ordering and independently scattered gates, retain all 12,288 roles apiece. The short-radius labeling checks cover 620,232 edges, 19 triples, 38 disconnected seeds and pin paths of length up to six. A separate rational model checks 1,572,864 simultaneous exchanges. Exchanging the pin path and raw bits alone instead changes a specified atom by a factor \(5/3\) at reciprocal scalar penalty three. Full original-strength certification uses the radii and runs above. [Exact checker and controls](../experiments/check_supplied_cycle_order.py)

    python3 -B experiments/check_supplied_cycle_order.py
