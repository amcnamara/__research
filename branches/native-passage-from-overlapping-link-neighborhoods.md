# Recovering hidden fiber pairs from sets of third sites

Given only signed ternary clauses, a deterministic polynomial algorithm attains ordinary loss at most \(s/12<3s/32\) on a class of connected nonlinear four-row lifts with \(s\) rows and a matching of parity errors. The largest pair codegree in the class is unbounded. The algorithm still works on an explicit family where every pair of sites sharing a row has the same growing codegree, and the number of full valid charts grows factorially per pair of repeated link classes. Both five-row native extensions attain the returned ordinary loss. The previous unique-third-site algorithm handles connected linear lifts. Chart recognition already becomes NP-complete at pair codegree two in general. [Linear propagation](propagating-fiber-pairs-from-one-site-in-a-linear-four-row-lift.md) · [Loss at a supplied chart](completing-the-free-fibers-of-dirty-quartets.md) · [Codegree-two hardness](graph-three-coloring-in-anonymous-four-row-charts.md)

## Recovering a sufficient chart

Write \(T(x,y,z)\) for the indicator of an unsigned scope, extended symmetrically, and \(L_x=\{\{y,z\}: T(x,y,z)=1\}\). In a valid chart let \(\tau\) exchange the two sites of each fiber. Flipping any two coordinates of a row gives another row. Flipping only one leaves the support. Consequently
\[
 T(\tau x,y,z)=T(x,\tau y,z)=T(x,y,\tau z),\qquad L_x\cap L_{\tau x}=\varnothing.
\]
Two sites with identical complete links cannot meet in any row. Swapping them anywhere preserves its support. Merge equal-link sites into classes, retaining their multiplicities. Every occupied triple of classes supports the entire Cartesian product. Also \(L_x=L_v\) implies \(L_{\tau x}=L_{\tau v}\) by moving \(\tau\) onto a different slot. Thus a true \(\tau\) induces an involution of classes pairing distinct classes of equal size. Conversely every valid quotient chart respecting class sizes extends by arbitrary bijections between the two classes of each pair. The number of extensions is the product of their sizes' factorials, one factor per pair. A canonical bijection in the named order suffices for search.

On the quotient write \(N(x,v)=\{w:T(x,v,w)=1\}\). Guess the partner \(x'\) of a fixed root class. For correct partners the open neighborhoods coincide. Within those neighbors, a proposed mate \(v'\) of \(v\) must have the same size and must satisfy
\[
             (N(x,v'),N(x',v'))=(N(x',v),N(x,v)).
\]
Form the buckets of ordered pairs of completion sets and class size. Opposite buckets have equal cardinalities. Singleton opposite buckets force a pair. Queue each forced pair, and reject any inconsistent assignment, unequal opposite counts or nonempty intersection of the two complete links. If all classes are assigned, expand by canonical bijections and validate the four address patterns of every group directly on the unsigned physical rows. For the signed rows, apply the component constructor to the resulting chart and score the ordinary word. An original tripartition guarantees every valid quotient is tripartite. Indeed mates have identical open neighborhoods and two sites on different shores have different open neighborhoods. A matching of parity errors is a property of the actual signed rows, so every valid chart retains that promise.

A sufficient condition for polynomial passage is that the correct root guess forces all classes by these operations. One transparent special case is that every quotient link separates its neighbors, meaning \(N(x,v)\) takes distinct nonempty values at its distinct neighbors. Connectedness then propagates every correct seed. The algorithm uses at most as many seeds as quotient vertices. Its dictionary computations, chart validation, source rounding and both named native extensions have polynomial cost on the explicit input. Only pairs whose completions are unambiguous are forced. Sources on which none of the seeds completes its chart need another argument. [Constructor](../experiments/anonymous_quartets_on_repeated_source_pairs.py)

## A growing nonlinear input and its complete chart count

Use three shores with physical labels \((u,x,s)\in\mathbb F_2^d\times\mathbb F_2^k\times\mathbb F_2\), with \(k\ge1\). For the three shore labels \((u,x,s),(v,y,t),(w,z,a)\) print exactly the triples satisfying
\[
       w=u+v,\qquad s+t+a=x\cdot y+y\cdot z+z\cdot x .
\]
The default pairs toggle the last bit. Every pair on distinct shores has \(2^k\) common third sites. The unsigned primal graph is complete tripartite, so its open neighborhoods distinguish only the shores. A link nevertheless separates all its neighbors. From the third-site set at fixed \((u,x,s)\), the outer coordinate recovers \(v\), the linear coefficient of \(z\) recovers \(y\), and the constant recovers \(t\). No two complete links on a shore agree. The name labels, row order, literal orders and signs may be arbitrary subject to the matching promise.

All chart involutions act by the following same transformation on the three shores:
\[
             (u,x,s)\longmapsto (u+h,x+g,s+g\cdot x+b).
\]
To prove necessity, fixing two sites leaves some choice of third site, and flipping the first two preserves its outer addition row. Thus their outer displacements are equal for every pair, giving a constant \(h\) on all shores. Move a single flip between the first and second positions using the transfer identity. Compare the two requirements on the last bit at every \(z\), at shifted third-site outer coordinate \(u+v+h\). The coefficient of \(z\) forces a common inner displacement \(g\). The constant then makes each site's last-bit displacement equal to \(g\cdot x+b\) with one common \(b\). Squaring the transformation forces \(g\cdot g=0\). For \(h\ne0\) this condition suffices. A single flip changes the required outer coordinate and any double flip preserves both equations. For \(h=0\) and \(g\ne0\), some other two sites give a common neighbor pair of the original and flipped first site, since \(g\cdot(y+z)\) takes both values. The only remaining choice is \(h=g=0,b=1\). The resulting number of unordered charts is exactly
\[
                         1+(2^d-1)2^k .
\]
For each actual vertex make \(b_0\ge1\) equal-link clones and replace every row by all \(b_0^3\) combinations of clones. The pair codegree is now \(b_0 2^k\) everywhere it is nonzero. If \(n=3\cdot2^{d+k+1}\) is the original number of sites, the exact count of raw charts becomes \([1+(2^d-1)2^k](b_0!)^{n/2}\). The quotient and one arbitrary bijection suffice for the ordinary witness. This is a structural search guarantee on a family whose source signs may hide a nonempty error matching. Its proof uses no supplied graph coordinates.

The checker scrambles seven such sources, generates a disjoint parity-error planting, and checks every returned quotient chart against the explicit classification. It finds 31 quotient charts and verifies reserved alternative clone bijections on 23,712 actual source rows. Returned words have total loss 21. Both named native extensions reproduce the original losses over 1,043,328 printed clauses. [Literal replay](../experiments/check_anonymous_quartets_on_repeated_source_pairs.py)

    python3 -Bu experiments/check_anonymous_quartets_on_repeated_source_pairs.py
