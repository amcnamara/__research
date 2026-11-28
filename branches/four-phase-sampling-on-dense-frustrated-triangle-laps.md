# Exact native sampling on dense frustrated triangle laps

At the original weight \(t=2^{-256}\), the fully frustrated three-lap family has a joint sampler for every native Boolean variable with polynomial expected bit cost. The guarantee holds with probability tending to one over the six stratified shuffles, including after conditioning the printed host to be simple. In particular it holds on simple expanding gap-NO instances on which one-site private heat baths and whole-lap orientation updates have exponentially small normalized flow. For a supplied named order the deterministic hypotheses are the two internal-wall inequalities below. The algorithm uses the order directly. The general conditional complexity objective remains open. [Native wall identity and hard layouts](a-wall-barrier-for-the-all-frustrated-triangle-heat-bath.md) · [Equilibrium obstruction to whole-lap updates](stationary-flow-of-whole-lap-private-orbits.md)

## Two internal-wall inequalities

There are \(n\) named triangles, \(4\mid n\), and three even laps of length \(n\). The equal-size classes \(P(v)\in\{000,011,101,110\}\) specify the slot parity on each lap. Independently shuffle the two lists on each lap. Write \(b_i\) for the geometric difference at mark \(i\), and \(z_i=b_i\oplus(i\bmod2)\). Each named three-bit record \(Z_v\) of the \(z\)'s is even. Conversely all assignments of such records are legal. Count only switches between consecutive \(z\)'s **inside** each lap. Write \(w_j\) for its count on lap \(j\), and \(w=\sum_jw_j\).

With probability \(1-o(1)\) both assertions hold simultaneously for all geometry words.

1. For every even phase \(\alpha\), if \(s=|\{v:Z_v\ne\alpha\}|\le n/2\), then \(w\ge s/8\).
2. If no record value occurs more than \(n/2\) times, then \(w\ge n/16\).

To prove the first bound, translate the records by \(\alpha\), preserving all switches, and put \(u=s/n\). Write \(H\) for binary entropy in bits and \(a_j=\Pr(Z_j=1)\) at a uniformly chosen name. Each nonzero even record has two ones, hence \(\sum_j a_j=2u\) and \(a_j\le u\). Given a joint type of \((P,Z)\), there are at most \(2^{nH(Z\mid P)}\) named assignments. Here the entropy of a multivalued variable has its usual Shannon meaning. The probability of any particular compatible triple of lap words at a fixed assignment is at most \(\operatorname{poly}(n)2^{-n\sum_j H(Z_j\mid P_j)}\), by the six binomial coefficients for the independently shuffled lists. There are at most \((n+1)^{16}\) types. Any two coordinates determine an even record, so \(H(Z\mid P)\le(2/3)\sum_jH(Z_j\mid P_j)\).

The disjoint even-odd adjacent pairs within lap \(j\) show that the two side counts differ by at most \(w_j\). Thus each conditional one-frequency differs from \(a_j\) by at most \(w_j/n\). The binary-entropy continuity bound gives \(H(Z_j\mid P_j)\ge H(a_j)-H(w_j/n)\) in the low-wall range used here. This follows by coupling the two Bernoulli variables with disagreement probability equal to the difference of their parameters. At most \(8\cdot2^{3n H(w/(3n))}\) triples of lap words have at most \(w\) switches. After summing types and possible counts, the probability exponent per name is bounded above by
\[
 4H(w/(3n))-\tfrac13\sum_jH(a_j),
\]
apart from a polynomial prefactor. Concavity gives \(\sum_jH(a_j)\ge 2H(u)\) for \(u>0\). For \(0<u\le1/2\),
\[
 4H(u/24)\le (u/6)\log_2(24e/u),\qquad
 H(u)\ge u(\log_2(1/u)+1).
\]
The second inequality follows from concavity of \(-(1-u)\log_2(1-u)\) between zero and \(1/2\). Their difference in the exponent at \(w\le s/8\) is at most \(-u/8\), using \(\log_2(24e)<25/4\). This absorbs the polynomial prefactor for \(s\ge C\log n\) with a sufficiently large fixed \(C\).

For smaller \(s\ge1\) set \(\delta=1/8\). There are at most \(\binom ns3^s\) named assignments. On each side of each lap at most \((1+\delta)s/2\) of its slots are ones when \(w\le\delta s\). The six binomial denominators therefore have product at least \([n/((1+\delta)s)]^{2s}\), using \(\binom ab\ge(a/b)^b\). Bounding the three starting bits and all switch positions gives exceptional probability at most
\[
 8\left[3e(1+\delta)^2(3e/\delta)^\delta(s/n)^{1-\delta}\right]^s.
\]
Its sum through \(C\log n\) tends to zero. A union bound over the four phases finishes the first assertion.

For the second assertion the distribution of the four record values belongs to the probability simplex with each coordinate at most \(1/2\). Its extreme points put mass \(1/2\) on two distinct records. Those differ in two coordinates, so \(\sum_j H(a_j)\ge2\) throughout by concavity. Now \(4H(1/48)\le\log_2(48e)/12<2/3\). The type calculation excludes diffuse words with \(w\le n/16\) with exponentially high probability.

### Conditioning on a simple printed host

In the original shuffle ensemble, the probability of simplicity stays bounded below by a positive constant independent of \(n\). This detail preserves the small-set bound without losing an additive error at the repaired sites. Let \(\mathcal L_d\) consist of layouts with distinct names at cyclic distances one and two in the printed order and \(d\) edge copies in excess of the distinct undirected edges. The probability of the distance condition tends to one, since the only possible collisions cross one of the three joins. The expected excess is at most 27, by counting repeated interior edges between independent laps and the three joins. In particular a fixed positive fraction lies in \(\bigcup_{d=0}^{1024}\mathcal L_d\). [Edge and join inventory](a-wall-barrier-for-the-all-frustrated-triangle-heat-bath.md#the-euler-host-expands)

For each layout at level \(d>0\), fix an endpoint occurrence of a repeated edge. There are \(n/2-O(1)\) same-parity donor slots on its lap that reduce the excess and retain the distance condition. Exclude slots within four positions, donors introducing an existing edge, and donors introducing a distance-two coincidence. Each excluded neighbor name occurs only three times and has degree at most six. With the original distance condition the four new edges are distinct. Conversely, in a proposed inverse exchange the two neighbors at either changed slot are distinct. Edges added at different slots cannot coincide with each other, since that would require a name equal to its own original neighbor. An inverse that increases excess must therefore repeat an unaffected edge. Given the first slot, either the donor is a neighbor of one of the first slot's neighbors, or a neighbor of the donor slot must be a neighbor of the moved first name. This allows only \(O(1)\) choices for the second slot. Each lower layout consequently has at most \(O(n)\) inverse exchanges. Counting these directed exchanges gives \(|\mathcal L_d|\le C_0\sum_{i<d}|\mathcal L_i|\) for an absolute constant \(C_0\). Iterating through 1024 proves the stated lower bound for level zero. All layouts have the same shuffle probability. The two internal-wall bounds, the earlier expansion estimate and the strict-basin comparison therefore hold with probability tending to one conditional on simplicity.

## A reference on three open laps

Put \(r_i=h_i\oplus(1-b_i)\), where \(h_i\) is the original private state. In units of the planted geometry/private mass \(W_*=2^{6n+1}t^{9n/2}\), the native joint mass of \((b,h)\) is a product over incoming edges. Edge \(i\), from its printed predecessor, contributes
\[
 t^{\mathbf1[z_{\rm prev}\ne z_i]/2+r_i\mathbf1[z_{\rm prev}=z_i]}
 H(h_{\rm prev},h_i)/2,\qquad
 H(0,0)=1+t,\quad H(0,1)=H(1,0)=H(1,1)=2 .
\]
This is the literal sum over the ordinary helpers, orientation and pads. Omit the incoming edge at the first slot of each lap and the helper factor alone at each second slot. The remaining weight is independent of the three first-slot flags \(r_i\). Fix them to zero for now. Write \(W_o\) for this open weight in planted units. Reinstating three independent fair start flags and the six omitted factors gives the printed law by rejection. Every missing factor is at most one. Their product is at least \(t^3[(1+t)/2]^6\) for **every** word, because a first-slot edge costs at most one unit of energy. The rejection restarts the entire draw. For absolute counts the free start flags have multiplicity eight.

At a name \(v\) a label specifies its even \(Z_v\) and its three private flags. There are at most 32 choices. In chart \(\alpha\) use the label \((\alpha,000)\) at each name as baseline. It has \(W_o=1\). Each open edge factor reads only its two adjacent names. Draw the graph joining such names, of maximum degree six. A nonbaseline support splits uniquely into connected components, with product weight across components.

For one component of size \(s\le n/2\), let \(D\) be the names with changed geometry. Evaluate its weight against the baseline exterior. The first internal-wall bound gives \(|D|\le8w\). Every remaining nonbaseline name has a nonzero flag at an interior wall or at a paid private error. Distinct names use distinct slots. With \(k\) paid errors this proves
\[
 s\le |D|+w+k\le9w+k,\qquad w/2+k\ge s/18.
\]
Each labeled component has weight at most \(2^{-14s}\). Its summed activity is at most \(r^s\), \(r=31/2^{14}\). Give larger components zero activity. Let \(Z_\alpha\) be the partition of the resulting gas of mutually disjoint, nonadjacent components. Retain a gas draw only if the total occupied size is strictly below \(n/2\). Its accepted configurations then comprise exactly the strict majority of this chart. The four strict majorities are disjoint, and every such configuration appears with weight \(W_o\).

## The fifth choice pays for the residual

For a canonical word outside all four majorities, a diffuse geometry has \(w\ge n/16\). Otherwise use its unique geometric majority. Its joint support has at least \(n/2\) names, while \(|D|\le n/2\) and the same counting inequality gives \(n/2\le9w+k\), even if that support is disconnected. Thus either \(w\ge n/20\) or \(k\ge n/20\).

The initial three bits and \(w\) internal switch positions give at most \(8\binom{3n}{w}\) open geometries. There are at most \(2^w\binom{3n}{k}\) canonical flag words of the indicated energy per geometry. All helper factors are at most one in planted units. On the wall tail use \(\binom{3n}{w}<(2^8)^w\) because \(3en/w\le60e<256\). This leaves at least 119 bits of suppression per wall. On the paid-error tail the corresponding saving is at least 248 bits per error. The residual mass \(R\) consequently obeys
\[
 R\le 8\left[(1+t)^{3n}\frac{2^{-119\lceil n/20\rceil}}{1-2^{-119}}
 +(1+2\sqrt t)^{3n}\frac{2^{-248\lceil n/20\rceil}}{1-2^{-248}}\right]\le 32^{-n}.
\]
For \(n\ge8\), each binomial sum factor is at most \(2^{n/256}\), and \(32\cdot 2^{n/256-119n/20}<2^{-5n}\). For \(n=4\) the ceiling gives the bound directly.

Choose among the four full gases with masses \(Z_\alpha\) and a fifth outcome of known mass \(e=32^{-n}\). For a gas selection draw and apply the strict majority test. For the fifth choice draw a uniform integer rank in a dyadic interval of mass \(e\), then stream over all canonical pairs outside the four majorities. Allocate to each an interval of length \(W_o\), returning its word if the rank is covered. Unused ranks reject. A common denominator is \(2^{(513)(3n)}\) at the original penalty. Each score has \(O(n)\) bits. This single pass takes \(32^n\operatorname{poly}(n)\) bit operations in the worst case and occurs with probability at most \(32^{-n}/4\), since each gas contains its empty component configuration. Under this five-way selection each returned canonical pair has the same probability factor times \(W_o\), including pairs in the residual.

A separate exact threshold expansion computes and samples an individual pinned sector in \(4^n\operatorname{poly}(n)\) bit cost, including the remainder. The direct streaming correction above already meets the budget of this sampler. [Threshold expansion and binary transfers](counting-majorities-on-the-three-frustrated-laps.md)

## Exact selection and completed draws

The weighted-host gas construction applies since \(7r<1/8\) at every closed neighborhood. On an induced host retain the original component activity and its size cap. Its deterministic activity evaluation enumerates at most \(31^s\) decorations on a supplied size-\(s\) component. The finite-depth insertion-ratio calculation needs logarithmic depth for inverse-polynomial accuracy, so these evaluations have polynomial bit cost. For an exact birth, pick one of 31 proposal slots per site, reject invalid start flags, and accept a legal decoration of weight \(a\) with probability \(a/(2^{-14})^s\). The resulting thinning probability equals the aggregated component activity divided by \(r^s\). The established weighted-host coupling from the past then draws the unlabelled gas exactly in expected polynomial time. [Induced-host counting, exact maps and vacancy coins](physical-xor-tables-with-the-parents-supplied.md)

For clarity, the selector obtains each \(Z_\alpha\) through exact vacancy coins. On successive induced hosts, let \(p_{\alpha i}\) be the probability a specified site is vacant. Their product is \(1/Z_\alpha\). Coarse insertion-ratio intervals supply rational upper enclosures \(u_{\alpha i}\) with \(p_{\alpha i}/u_{\alpha i}\) below one and within \(O(1/n)\) of one. The scaled-coin construction implements each quotient exactly with independent vacancy draws. Set \(U_\alpha=\prod_i u_{\alpha i}\); the corresponding all-pass coin has probability \(A_\alpha=1/(U_\alpha Z_\alpha)\) bounded below by a constant. Give the fifth chart empty host, \(U=Z=1\), and prefactor \(e\), with prefactor one on the other charts. Propose index \(j\) in proportion to its prefactor divided by \(U_j\), requiring all the other charts' all-pass coins. The accepted weight is exactly proportional to its prefactor times \(Z_j\). This accounts for unequal chart pressures on the actual order.

For each occupied component, independently repeat its labeled thinning proposal until it accepts. Its probability of occurrence in a gas is at most its activity, by removing it. After multiplying that probability by its expected decoration cost, the contribution is at most \(r^s\operatorname{poly}(n)\). There are at most \(36^{s-1}\) rooted size-\(s\) sets, by encoding a canonical depth-first return walk. The sum of \(r^{|C|}\) over all connected sets is at most \(nr/(1-36r)\), and each site's occupancy probability is at most \(r/(1-36r)\). Markov's inequality bounds the probability of failing a gas majority test by \(2r/(1-36r)\). Consequently the five-way proposal returns an open word with probability bounded below uniformly. The printed acceptance floor above is a positive constant at the fixed \(t\).

The mean acceptance has a stronger bound. The printed correction reads at most nine names, at the first, second and last slots of the three laps. With probability at least \(1-11r/(1-36r)\) a gas draw has a strict majority and every one of those names is at baseline. If all three free flags are zero, the missing factors have product one on the zero phase. Each other even phase has exactly two join walls, with exactly one \(00\) helper, giving product \(t(1+t)/2\). Including the probability of choosing a gas and the \(1/8\) start-flag event gives printed acceptance greater than \(t/20\), uniformly in the order and the four gas masses.

Finally choose the first core spin fairly and propagate the triangle differences along the articulation chain. All \(3n\) native core pads are fair. An ordinary helper is fair except at private endpoints \(00\), where its zero and one weights are \(t\) and one. These are the exact microscopic conditionals. The resulting full native proposal equals the target, with order-two importance moment one. Its size-uniform running time applies on the stated wall promises. Testing those promises on an arbitrary order has not been reduced to polynomial time here.

The absolute native partition is also \(8W_*(e+\sum_\alpha Z_\alpha)\) times the one-attempt printed acceptance probability. The gas counts have deterministic relative enclosures. Estimating the remaining Bernoulli probability from independent attempts gives a randomized relative approximation scheme at this fixed \(t\), by the uniform acceptance lower bound.

## Literal controls

On 204 original clauses the program enumerated all 1,048,576 geometry/private pairs. It compared the closed and printed total masses with independent private transfer sums and the printed total with the full native block contraction. In units of \(W_*\), the base-two log floors of the four printed strict sectors and remainder were \(0,-254,-255,-255,-254\). The corresponding open floors including the three free flags were \(3,3,3,3,-248\). Gas mass times majority acceptance reproduced each separate canonical sector exactly. The overall probability per five-way attempt of producing a completed printed draw was between \(0.03124999\) and \(0.03125\) on this fixture. Both ends of the residual rank interval and its first unused rank were checked. The executable compared 192 full microscopic atom probabilities with the literal clause losses, tested all 65,792 geometries on two orders, and returned complete words on 204, 612 and 1,224 original clauses. The last order is a simple six-edge-connected printed host. [Exact sampler](../experiments/four_phase_native_triangle_laps.py) · [Finite mass and original-strength draw checks](../experiments/check_four_phase_native_triangle_laps.py)
