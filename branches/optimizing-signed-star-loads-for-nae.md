# Optimizing signed incident-edge loads for native NAE

Aggregate the pair signs of the actual proper signed NAE clauses into \(J_{ij}=\sum_{c\supset i,j}e_{ci}e_{cj}\). On any physical sign word \(x\),
\[
                    4V(x)-m=\sum_{i<j} J_{ij}x_ix_j.
\]
There is a polynomial-time recognizable family on which one minimum-weight perfect matching constructs an exact minimum-loss word. The earlier convex-factor solver reads its scopes from maximal monomials or takes them as supplied. On the native quadratic every maximal monomial is a pair. The recognition below reconstructs hidden larger scopes from their overlaps and signs. The method allows each four-site group to choose among all six two-against-two patterns. Groups can affect each other throughout a connected graph. It also gives an additive error test on approximate inputs and a lower bound on that test on every signing of the dense high-girth source.

## Recognizing the pair coefficients

Use a family of sets \(C\) such that each site is in at most two sets and every two different sets meet in at most one site. In each set permit one nonnegative weight \(\lambda_C\) and a sign \(s_{Ci}\) for each member. The modeled pair coefficient on \(i,j\in C\) is \(\widehat J_{ij}=\lambda_C s_{Ci}s_{Cj}\), and is zero for an uncovered pair. Signs at two memberships of one site can differ. Ignore sets of size at most one and sets of zero weight.

Here is an elementary polynomial recognition algorithm, including components having more than one possible partition. Within the nonzero support graph the sets are cliques partitioning the edges, with each vertex in at most two cliques. Equivalently the support is the line graph of a simple graph, with the sets as its nonsingleton stars. Work separately on each connected component with an edge. At a seed site \(e\) choose any neighbor \(f\). Partition its other neighbors into the group sharing its first endpoint with \(f\) and the group at its other endpoint. Neighbors nonadjacent to \(f\) must be in the other group. Of the neighbors adjacent to \(f\), at most one can also belong there: a root edge at the other endpoint of \(e\) meeting \(f\) must use the far endpoint of \(f\), determining that edge uniquely. Enumerate these linearly many possibilities including no exception.

Both putative stars at \(e\) are now known. Moving to a neighbor \(j\) through a known star \(C\) determines its entire other group as \(\{j\}\cup(N(j)\setminus C)\). Propagate these determinations, discarding inconsistencies, and verify explicitly the clique, coverage and membership conditions. This enumerates every valid edge partition of that component. Isolated sites are free. In each proposed clique test equality of the magnitudes and recover relative signs from its edges at any pivot, then check every pair. Different components can choose their best partition independently.

## A matching that minimizes the native objective

Write \(d_C=|C|\) and \(h_C=\#\{i\in C:s_{Ci}x_i=+1\}\). The energy in a set is the discrete convex function
\[
            F_C(h_C)=\frac{\lambda_C}{2}\big[(2h_C-d_C)^2-d_C\big].
\]
The recovered counts can now be passed to the convex-factor matching solver; the following is an equivalent perfect-matching construction. [Earlier convex-factor solver](joint-residual-controls.md#recovering-a-joint-assignment) Pad a site of only one membership by a private singleton of zero cost, so it has two ports. Omit sites with no memberships. For each incidence make a port vertex. If the site's two local signs agree, link its two ports by an edge of zero cost. If they differ, introduce a private vertex linked to both ports by zero-cost edges. When a port is matched away from this wire it encodes a positive local literal. The first wire permits both bits equal, and the second requires exactly one positive.

Create \(d_C\) slots per set. Each local port can match its \(j\)-th slot at cost \(F_C(j)-F_C(j-1)\) for \(1\le j\le d_C\). Join all slots over all sets to one zero-cost clique, adding an optional dummy in this clique if needed so the entire graph has even order. Once the wires and occupied slots are fixed, the remaining slots and dummy have even size and can be matched freely. For any physical word take the cheapest \(h_C\) slots at each set. Convexity makes these the first \(h_C\), giving cost \(\sum_C[F_C(h_C)-F_C(0)]\). Conversely every perfect matching decodes a physical word, with matching cost at least this expression. A minimum-weight matching therefore returns a minimizing word in deterministic polynomial time. The graph has polynomial size and rational costs may be scaled to integers. [Edmonds, weighted matching](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p125_A1b.pdf)

For a computed template set \(R=\sum_{i<j}|J_{ij}-\widehat J_{ij}|\). Each word's pair energy changes by at most \(R\). A word minimizing the modeled energy therefore satisfies \(V(x)\le \min V+R/2\). In particular \(R<2gm\) suffices on YES at the original threshold. The result can always be scored on the original unsigned failure indicators.

A supplied family of sets, or any partition from the recognizer, admits a polynomial seven-approximation to the least coefficient error at those sets. In a clique enumerate a pivot, setting the other relative gauges to their observed pivot signs (choose either sign for a zero). Test these gauges at every observed magnitude and at zero and retain the least error. For optimal local parameters \((\lambda,s)\), one optimal magnitude is zero or an observed magnitude, by the median rule applied to \(J_{ij}s_i s_j\). Write \(E\) for its error, \(M=\sum||J_{ij}|-\lambda|\), and let \(b\) observed signs disagree with \(s_i s_j\). Then \(M\le E\) and \(\lambda b\le E\). A uniform pivot introduces an observed pair disagreement only if that edge or an edge joining it to the pivot was wrong. Each wrong edge appears less than three times on average in this count, giving at most \(3b\) expected disagreements. Each disagreement adds at most \(2\lambda\) to the magnitude error. Some tested choice costs at most \(M+6\lambda b\le7E\). Uncovered pairs add their exact fixed error. This approximation pertains to the given clique geometry. The algorithm also tries every alternative geometry with precisely the observed support when that support is a line graph.

## A connected source with no forced pair

Take the square torus \(C_t\mathbin{\square} C_t\) for even \(t\ge4\), using its edges as sites. At each degree-four vertex print all four positive triples of incident sites, optionally switching the signs of each site globally and reversing entire clauses. Every site has six occurrences, and the aggregate clique coefficients have magnitude two. Each local unsigned incidence is a row permutation of \(J_4-I_4\), with trivial real kernel. This remains true up to row and column switches.

The horizontal-edge two-factor supplies one perfect word. Each elementary square has alternating occupied and unoccupied edges. Flipping its four bits supplies another two-factor. For any two distinct edges \(e,f\) at least one of the two squares incident to \(e\) misses \(f\), since those squares share only \(e\). Both products \(x_ex_f\) therefore occur among perfect words, even for pairs within one clause. A disjoint collection of \(t^2/4\) squares can be flipped independently. The matching computes an optimum without fixing a pair that all solutions must share, even on arbitrary independent incidence switches where the optimum can be positive. [Native pair certificates](finding-small-spectral-subspaces-for-nae.md) · [Distinct clause representatives](selecting-opposite-pairs-by-clause-matching.md)

Exact optimization becomes NP-hard if a single positive clique has even nearly uniform arbitrary pair weights. Start with an \(n\)-site proper linear signed NAE gap source, add \(n\) free sites, and print all positive triples of the \(2n\) sites in addition to the old signed rows. Every old word can be extended by complementary dummy bits. At \(h\) positive sites the new rows cost \(\binom h3+\binom{2n-h}3\), minimized at \(h=n\). Thus the minimum over the free sites at each old word equals its original loss plus \(2\binom n3\). Every coefficient is positive and lies in \(\{2n-3,2n-2,2n-1\}\) for \(n\ge3\). Repeating the baseline can further decrease the relative spread. This reduction preserves exact optimization and grows the native occurrence degree. Its relative gap is diluted.

## An error floor on the unmodified high-girth source

On a proper triple system of incidence girth greater than eight, *every* template of the above form, even with a separately chosen support graph, satisfies
\[
 R\ \ge\ \sum_i(d_i-2)_+\ \ge\ 3m-2n .
\]
Here \(d_i\) is the site's native occurrence count. Taking the zero matrix gives \(R=3m\). Thus on the dense growing-girth reduction changing the clique geometry can cover only a small fraction of the coefficient mass in this norm. The claim is about this additive-error certificate, and permits any signing or original word. [Dense high-girth source](depth-of-native-nae-clause-circuits.md)

Orient the three site pairs of every native clause cyclically. Site \(i\) has \(d_i\) outgoing neighbors, one from each incident clause. The corresponding target coefficients have absolute value one. Two such neighbors form a missing target pair: their path through their two clauses and \(i\) is a simple length-four incidence path, and a common clause would give a shorter second path. The same missing pair occurs for at most one center because two distinct paths of length four give a cycle of length at most eight.

Charge each outgoing pair's error to its center. A neighbor outside both template groups there costs one. If a group of weight \(\lambda\) contains \(q\) outgoing neighbors, their spoke errors cost at least \(q|1-\lambda|\). The \(\binom q2\) missing pairs among those neighbors each carry model magnitude \(\lambda\), since a pair has just one owner. These missing-pair charges are disjoint over centers and groups. For \(q\ge1\),
\[
        q|1-\lambda|+\binom q2\lambda\ \ge\ q-1 .
\]
There are at most two groups at the center. All actual spokes are charged exactly once, and every charged absent pair is distinct. Summing the resulting lower bounds proves the claim.

[Finite recognition, optimization and error checks](../experiments/optimizing_signed_star_loads_for_nae.py)
