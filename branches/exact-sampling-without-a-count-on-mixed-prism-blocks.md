# Exact sampling without a count on mixed prism blocks

Independent verification and strengthening of [the projected pair rule](centered-correlations-on-two-signed-prism-gates.md#growing-graphs-given-projected-tables), d0c46857. This is interval refinement for exact random generation by self-reduction. The input is a **supplied** finite rational pair system with the parent's orientation and pin convention. The output has exactly its normalized law under independent fair bits. The bit cost is expected polynomial. No deterministic worst-case time for exact draws, exact partition function or acquisition from anonymous clauses follows.

## Conditioning and the sharper estimate

Absorb loops and pins, multiply parallel tables, reject empty support and keep residual activities \(0\le\lambda_v\le1\). Orient a table toward the current root, transpose when needed and divide by the 00 weight to write it as
\[
 \begin{pmatrix}1&b\\c&e\end{pmatrix},
 \qquad 0<b,c\le 1/2,\quad 0\le e\le\min(b,c).
\]
An edge to a root fixed at zero modifies its neighbor's activity by \(b\). A root fixed at one contributes scale \(c\) and multiplier \(e/c\). The root's own activity must also be paid when it is one. A zero multiplier kills the occupied state without removing the vacant choice. Verify contradictory fixed pairs before drawing. The residual all-vacant mass is positive. The parent preprocessing allows validation **after** folding. In particular the product may pass when one of its individual input tables fails.

Let \(R_v\) be occupied mass divided by vacant mass. Remove \(v\), then switch its incident factors in order from their row zero to their row one. To divide two consecutive partition sums, omit just the changing incidence. All earlier incidences keep their row one unaries, all later ones row zero. This includes *other incidences of the same neighbor* when using unfused tables that each pass. Thus for \(d\) active incidences
\[
 R_v=\lambda_v\prod_{i=1}^d y_i,\qquad y_i=f_i(x_i)=\frac{c_i+e_i x_i}{1+b_i x_i}
\]
where \(x_i\) is that neighbor's ratio in its particular hybrid instance. Every hybrid still has positive vacant mass and activities at most one, also after arbitrary feasible pins. All ratios lie in \([0,1]\). The two orientations of an inconsistent vertex need not admit this condition. For example, use two opposite-sign hard blocks with weights \(M_1(i,a)M_1(1-i,b)\) from the parent. Pins \((a,b)=(1,0),(0,1)\) force opposite values of \(i\).

The crude sum of slopes suffices for fixed error. To draw exactly by refinements, the error must contract faster than the number of children grows. For any \(x\in[0,1]\), \(y=f(x)\le 2/3\) since \(c\le1/2\) and \(e\le b\le1/2\). The magnitude of \(f'\) is at most \(1/4\), by \(bc\le1/4\) for negative slope and \(e-bc\le e-e^2\) otherwise. At \(y>1/2\) the slope must be positive and
\[
 f'(x)=\frac{e-by}{1+bx}\le\frac{b(1-y)}{1+bx}\le(1-y)^2.
\]
The last step uses \(b\le1-c+(b-e)x\). In the sum \(\sum_i |f'_i|\prod_{j\ne i}y_j\), replace each small \(y_i\le1/2\) and its slope bound by \((1/2,1/4)\). Use the sharper bound for the others. The resulting function is separately convex in each remaining \(y_i\in[1/2,2/3]\), so an endpoint maximum suffices. With \(j\) half endpoints the resulting upper bound on the sup-norm Lipschitz constant is
\[
 D_d=\max_{0\le j\le d} (2/3)^d (3/4)^j (d+2j)/6 .
\]
Aligned edges at the two extreme child ratios attain each endpoint expression as a function of the input ratios. No independence of the child measures is needed for the bound.

Charge \(B=\max(1,\lceil\log_2 d\rceil)\) at a nonleaf. Put \(z=201/100\). Then
\[
 z^B D_d\le999/1000.
\]
For degrees 1 through 6 the six values of \(2^B D_d\) are \(1/2,1/2,7/9,16/27,224/243,512/729\). For \(d\ge7\), \((3/4)^j(d+2j)\le d\) by induction. With \(2^B\le2d\) and \(B\le d\), the result follows from
\[
 z^B D_d\le (d^2/3)(67/100)^d\le999/1000.
\]
The last bound holds at seven and decreases thereafter. [Lean 4.19](../lean/ExactPrismCavityWidth.lean) proves the small-degree cleared bound, the induction over endpoint counts and the last large-degree inequality. Checking with trust zero and warnings as errors gives only propext and Quot.sound for the two inductions and no axioms for the finite calculation. The differential and algorithmic arguments here are on paper.

## One random threshold per bit

The [exact entry](../experiments/exact_draws_by_interval_refinement_on_mixed_prism_ports.py) uses the original projected table preprocessing and pin update. With budget \(L\ge0\), return the exact activity at a leaf. If \(B>L\), return \([0,\lambda_v(2/3)^d]\). Otherwise recurse with \(L-B\), apply each fractional-linear map to both endpoints and sort, multiply, then round the two endpoints outward to multiples of \(2^{-2L-12}\). All intervals stay in \([0,1]\).

Widths are at most \(z^{-L}\). The exhausted case with \(L\ge1\) has \(d>2^L\ge2L\), and \(4z/9<1\). For the recursive case the image width before rounding is at most \(D_d z^{B-L}\), by integrating the derivative along the line between opposite optimizing corners. The two rounding errors sum to at most \(2^{-2L-11}<z^{-L}/1000\). A recursion tree has at most \(2^L\) leaves since \(d\le2^B\), and depth at most the number of sites. Hybrid activities are products of input ratios over removed incidences, of polynomial bit length. Child endpoints are rounded or explicit bounded-bit cutoffs. Even the temporary rational product of all child images has bit length polynomial in the input and \(L\).

Convert the root interval by \(r\mapsto r/(1+r)\). Use a single infinite fair binary fraction \(U\) for this site. At level \(L=0,1,\ldots\) compare the cell given by its first \(2L+12\) bits to the probability interval. If the entire cell is below the threshold return one. If the cell is above it return zero. Otherwise extend the **same** prefix. The set still unresolved after this test has measure at most \(z^{-L}+2\cdot 2^{-2L-12}\). Ties have measure zero. The expected total work is bounded by a polynomial times a convergent sum of polynomials in \(L\) times \((2/z)^L\). Successively conditioning on chosen bits gives the exact joint law. This is a bit-cost argument. Sampling a new fraction at every ambiguous test could bias the answer.

## From a supplied graph to a named thermal sample

The [physical implementation](../experiments/check_exact_thermal_and_occupied_prism_draws_on_numbered_sat.py) includes a growing compiler. A supplied looped multigraph with a common orientation has two gates \(E(a,b,x), E(c,d,x\oplus s)\) per edge with private \(b,d,x\). The projected tables are \(M_s=(2,1,1,1-s)\) in row-major order, with uniform terminal activities. Draw the terminals exactly. At 00 toss a fair bit for \(x\), otherwise take \(x=sc\) at every allowed pair. The leaves are forced. This yields uniform full gate assignments by the multiplicity in \(M_s\). For a source chain of even length the alternating twin labels have local multiplicities two and one in either order, independent of value after pairing. Service words are unique. Each spare and each of the three shore-selecting edges has three choices. Thus the exact compiler can sample uniformly inside each assignment by independent local choices. The recovered permutation between producer coordinates and signed bundles is used explicitly. This grants the compiler's layout.

More generally suppose \(g>0\) compatible logical ground words at a known floor can be sampled uniformly and independently, with equally many named lifts for **every** feasible logical word. We need no count, even of \(g\). For rational \(q\) with \(0<2^N q\le1\), make the following independent proposals until one succeeds.

1. At relative weight one, output one uniform ground draw.
2. At relative weight \(2^N q\), propose a uniform \(N\)-bit spin. Reject infeasible and ground proposals. On positive integral energy gap \(h\), accept only if a \(q^{h-1}\) coin succeeds and **two fresh independent logical ground words agree**.

The collision has probability \(1/g\). Before dividing by the common proposal normalizer \(1+2^N q\), each ground word therefore gets mass \(1/g\), each feasible off-floor word \(q^h/g\). Restart both arms on rejection. The success probability is at least one half. At polynomially bounded energies and the registered rational weight all these coins have polynomial expected bit cost. Lift the winning logical word uniformly along the affine solution space of the disjoint original pairs. Comparing **logical** words is essential because the proposal on the second arm is logical. This extension needs independent exact ground draws, known feasibility and floor, and constant lift multiplicity. A supplied estimate of total mass or approximate ground draws alone do not furnish these hypotheses.

## Receipts

Run the [rational interval tests](../experiments/check_exact_draws_by_interval_refinement_on_mixed_prism_ports.py) and [physical tests](../experiments/check_exact_thermal_and_occupied_prism_draws_on_numbered_sat.py) with Python 3, then check ExactPrismCavityWidth.lean in lean/. In six four-vertex systems all partial pins gave 130 empty cells and 536 live root tests. The checker compares 3,216 intervals and the parent's ordinary approximation with the literal product law, checks 44 additional orders at unfused parallel edges and 9,648 dyadic cell decisions, and verifies 712 sampled words. A tape just below probability one quarter forced five refinements. The clocked approximation and the almost-surely terminating sampler have distinct guarantees.

Complete graphs with one loop per vertex through 41 vertices and 861 gate blocks were instantiated through the original spin coordinates, without printing large SAT files. The named test uses the six-sided opposite gate pair, one reserved raw pair, 404 observations and \(2^{6221}\) exterior lifts per feasible spin. The physical hosts are those of [the signed continuation replay](which-centered-prism-observations-survive-a-further-exact-one-constraint.md), with 389,310 registered pivots. In each layout one seeded run took the ordinary ground arm. A second deliberately chosen finite tape forced the hot arm, a feasible one-spin edit one energy step higher, and two identical but separately generated logical ground words. This tests a positive-probability branch. The forced tape gives no estimate of its frequency.

| Print | Single-layer energy pair | Single-layer clause costs | Registered clauses per word | Registered costs |
|---|---|---|---:|---|
| bare | −96, −95 | 4,113 and 4,301 | 221,906,700 | 1,042,209 and 1,133,765 |
| decorated | −96, −95 | 4,109 and 4,287 | 291,982,500 | 1,056,785 and 1,143,471 |

Both words had marker zero in each run. Only the first cost is below the native threshold 1,094,934.375 on each print. This concerns these particular lifts. The conditional thermal law is on named exteriors, and completing the pivot and private names for scoring can produce either native verdict.
