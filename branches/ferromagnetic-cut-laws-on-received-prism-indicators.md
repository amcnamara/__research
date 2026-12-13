# Ferromagnetic cut laws on received prism indicators

**Working result, December 13 UTC.** [The executable reader](../experiments/ferromagnetic_indicator_cuts_on_the_measured_sat_prism.py) gives an exact expected-polynomial draw on a sparse class of [numbered two-name SAT inputs](deciding-sat-from-two-unobserved-physical-names-of-a-planar-prism.md). It recognizes the effective graph and sign origin, samples its cut without a partition function, and prices the two possibly different old shores. It reaches a family of nonplanar grids where the earlier packed sampler costs exponentially many proposals and every small syndrome tree fails. The general implication from the external premise \(\mathrm P=\mathrm{BQP}\) stays open.

## Hypotheses read from the input

Use [the surviving-shore reduction](packed-information-sets-on-surviving-sat-prism-shores.md). For each old shore, cancel equal appearances of every state indicator in each observation on the three actual minimum fillings of an old edge. After this operation at most one indicator per edge may survive. Discard an old shore only for inconsistent affine equations, and require at least one survivor. The homogeneous bipartite old source, frame pins, original logical map, constant physical multiplicity and the disjointness of the named pairs are checked by the parent. The laws below use this same uncollapsed thermal input.

On a remaining shore recover the affine indicator expressions in \(h\) free coordinates \(u\). After summing the private options, extracting the constant \(C\) and cancelling opposite preferences, require the following on the remaining masks \(m_e\).

1. Every net weight is one copy. This gives a factor \(2^{-\mathbf1[m_e u\ne b_e]}\) per mask. Balanced occurrences still contribute their extracted constant.
2. The preferred equations admit a common solution \(u_*\). The existing echelon pass on any independent spanning subset followed by direct verification tests this. A discordant sign in an otherwise compatible system makes this method decline. It does not certify infeasibility.
3. The masks span \(h\) dimensions and have a graphic representation by distinct labelled edges. Give the empty code of dimension zero its deterministic value.

For every claimed representation select a mask basis and check that the corresponding edge incidences are independent. For every other mask verify that its binary expression in the basis gives exactly its stated incidence. Consequently the vector \((m_e(u+u_*))_e\), with \(u\) free, ranges bijectively over the cuts of the recovered graph. Vertex bits on a disconnected graph have the same multiplicity \(2^{|V|-h}\) per cut. The basis inverse converts the cut back to \(u\).

Grant [Bixby–Wagner recognition and the labelled verification](signed-cut-decoding-on-cographic-row-syndromes.md). The executable has a general fallback if the earlier CMR executable is installed. For the two tests below the following elementary searches already succeed without an external recognizer.

* For rank five and nine columns, enumerate the weight-three words of the generated code. On \(K_{3,3}\) these are exactly the six stars. A cut using \(a,b\) vertices of its two sides has size \(3(a+b)-2ab\), which equals three only for one vertex or its complement. The two stars containing a column give its endpoints.
* Count, at each column, unordered pairs of other columns whose sum equals it. Try the columns with count at least two as a basis. In that basis a unit labels an edge to vertex zero and a sum of two units labels an edge between the corresponding vertices. Check the entire representation. Also try the ordinary first basis.

## Exact bond and sign draws

On \(G=(V,E)\) write \(f\) for a vertex coloring. The product for \(u\) is \(2^{-|\delta(f)|}\). For each edge use the identity
\[
 2^{-\mathbf1[f_i\ne f_j]}=(1+\mathbf1[f_i=f_j])/2 .
\]
Hence the bond set \(B\subseteq E\) has weight \(2^{c(B)}\), where \(c\) includes all isolated vertices. Independently fair-color its components. This is the ordinary \(q_{\rm RC}=2,p=1/2\) law. Grant [Guo and Jerrum, equation (3) and Theorem 7](https://arxiv.org/pdf/1605.00139) and the [prior signed bond comparison](bipartite-bonds-for-the-named-spin-pair.md). The common shift was found before this step.

Use exactly the lazy Metropolis kernel in that theorem. Choose one edge uniformly and a uniform digit in \(\{0,1,2,3\}\). At zero open it. At two or three close it. At one leave it open if already open, or open it if its endpoints are connected by the other open edges. Otherwise keep it closed. Thus an open edge closes with probability \(1/2\) conditional on selection. A closed edge opens with probability \(1/2\) if its endpoints are connected and \(1/4\) otherwise. Each map is monotone in inclusion.

For \(M=|E|>0\), let \(t\) mix to total variation \(1/(4M)\), polynomial by the cited theorem. Under the same random maps the expected size difference from the full and empty initial states is at most \(2M/(4M)=1/2\). Monotonicity therefore gives coalescence by time \(t\) with probability at least \(1/2\). An independent coalescing block anywhere in the history suffices. Extend a single random history backwards by doubling and replay it in forward time from both extremes. The geometric bound on independent blocks gives expected \(O(t)\) maps including replays. The return equals the eventual value at the present from every sufficiently early start. In particular its law is the stationary limit. The empty prefix needs no updates. A straightforward implementation pays at most linear graph work per update.

## Recovering both unknown masses

Let \(g_s\) be the number of feasible logical grounds on a shore. For an ordering of its edges write \(d_i\) for the probability of different endpoint colors before inserting edge \(i\), sampling with only the preceding factors. Keep the full vertex set in every prefix. Then
\[
 g_s=C_s\,2^{h_s}\prod_{i}(1-d_i/2).
\]
To supply the [exact product coin](normalizing-prism-shores-without-pilot-tosses.md), return a prefix disagreement thinned by \(3/4\). Its mean is \(3d_i/4\), exactly \(3/2\) times the missing factor probability. This comparison uses **direct products**. The vacancy implementation for reciprocal products crosses its two lists. Here the constant and the list of the same shore go together.

For completeness take \(K\) the least power of two at least the larger edge count and one. Choose a candidate shore fairly, test its constant divided by the larger constant to power \(1/K\), then test the \(K\)-th root of its product by the parent coin. Retry on failure. At least one side has root constant one, and each product root is at least \(1/2\). The base winner odds are \((g_1/g_0)^{1/K}\). Stop the resulting independent \(\pm1\) walk at \(\pm K\). The exit side has odds \(g_1/g_0\). As in the parent, doubling the exit distance squares the odds and requires at most four expected previous exits. The total is at most \(K^2\) expected base winners, with a bounded expected number of scaled calls per winner. Draw a fresh cut from the chosen full graph and restore the original three-way choices uniformly conditional on their indicators. A sole surviving shore needs no contest.

**Shared terms.** A second route avoids prefix comparisons on the growing test. When both dimensions agree, tag a mask by the set of received old edges carrying it, ignoring sign. Visit common tags in descending order of the smaller triangle count and retain those that preserve independence on both sides. Require a full basis. In each graph express every mask in that basis. Subtracting each origin first makes the basis evaluations \(y\) common binary coordinates. Check the two complete sets of coefficient masks for their intersection \(J\) and respective differences \(E_s\). Every common basis unit lies in \(J\). If either difference exceeds the binary length of the number of old vertices, use the general contest.

Otherwise choose a shore with weights \(C_s\). On the first graph retain only the edges of \(J\), draw its bond law and read \(y\) from the common units. Accept with probability \(2^{-\sum_{m\in E_s}(my\bmod 2)}\). Restart both choices on rejection. This is exact since the proposal contributes the common factors times \(C_s\) divided by one common constant. Back substitution uses the chosen shore's basis and sign shift. The mean trials are at most \(2^{\max_s |E_s|}\). An accidental alignment of the tags is harmless because only the final verified changes of coordinates are used.

Finally call the [thermal collision correction](../experiments/exact_draws_by_interval_refinement_on_mixed_prism_ports.py) with the uniform ground procedure above. At logical size \(N\) and registered penalty ratio \(q\le2^{-N}\), the proposal weights are \(1,2^Nq\). Return a ground on the first arm. On the second draw a uniform logical string, require feasibility and positive energy gap \(l\), and accept with probability \(q^{l-1}\) times the event that two fresh grounds coincide. That event has probability \(1/\sum_s g_s\). Thus every accepted atom has its exact relative weight including the positive-energy tail. At most two attempts in expectation suffice. Restore the uniform named lift and read the requested pair. Expected polynomial time suffices for every fixed positive TV tolerance by truncation. At the returned law's exact level there is no cutoff.

## A nonplanar family with sparse information

Take an \(s\)-by-\(s\) square grid. In each cell put a \(K_{3,3}\), with six vertices numbered zero through five locally. Link horizontal neighbors by one edge from local vertex one in the left cell to zero in the right. Link vertical neighbors from vertex four above to three below. Call the graph \(H\). Every vertex is incident to at most one external edge and \(H\) has no triangles. Let \(H'\) omit the first horizontal link. Use \(s\ge2\). For the side-one test use an internal deletion instead. Both have minimum degree at least two.

For the first old shore use one mask \(x_i\) per vertex of \(H\) and one mask \(x_i+x_j\) per edge. On the second shore do this for \(H'\). These are the cut generators after adjoining an apex. All other vertices have degree at most five after adding it. Each unit belongs to at least two column triangles while every pair belongs to exactly one, by triangle-freeness before adding the apex. The recovered basis therefore consists of the units, in arbitrary order. Each cell retains its own disjoint nonplanar minor for \(s\ge2\). The dimensions are \(h=6s^2\) and the first graph has \(M=17s^2-2s\) masks.

**One physical instance for both orientations.** In [the constructor](../experiments/check_recovered_sparse_prism_cut_laws.py) use one old edge for a unit with three neighbors in \(H\), and three chained edges with readings \(x_i,1-x_i,x_i\) when it has four. Use these same unit allocations on both shores and the same old edges as carriers. Each chained set contributes a net one-copy preference and a scalar two. Each pair sum gets an extra edge, enforcing its XOR with the units. The second shore has one fewer pair edge and the unused edge has three choices there. An unshared pair allocation may be placed anywhere outside the common unit carriers. Pad to an even prism side with fewer than six extra unused edges. The total number of old edges before padding is \(25s^2-10s\). The physical multiplicities satisfy
\[
 C_0/C_1=2/3 .
\]

Use the three available slots \(A,A,1-A\) per active edge and the disjoint three slots of the other orientation. A chain of three has five free slots after copying. An unchained unit has three. Inactive slots are constants \(1,1,0\). After accounting for signs, if an equation would fail on its inactive orientation, append a spare middle digit zero in the active orientation and one in the inactive one. There are two opposite middle readings on each old edge, one for each orientation. Distinct equations on a given shore take distinct middle digits since the chain and pair equation count is at most the number of old edges. The program also adds consistent transposed rail comparisons, keeping the first old vertex free as the probe. Convert the disjoint spin scopes into [saturated physical pair measurements](disjoint-pairs-of-physical-names-at-the-original-planar-sat-ground-level.md) and read this old vertex through the two free names left in its bundle. This construction requires no measurements of more than two physical names. The common unit carriers have the same received tags on both orientations. They precede any pair tags under the triangle rule. The verified common coordinates recover \(M-1\) shared terms and one difference, so two expected proposals suffice.

Let \(p\) be the ground XOR probability, namely the first shore probability. If \(d\) is the disagreement probability across the absent link under the second shore, then \(p/(1-p)=(2/3)(1-d/2)\). Conditional on all other spins, an endpoint on the second shore has at most four incident factors. Either color has probability at least \(1/17\), so \(d\ge1/17\) and \(1/4\le p\le 11/28\). The thermal error is at most \(2^N q\). In particular the equiprobable-shore prescription, always taking either preferred ground, and choosing only by the constants (probability \(2/5\)) each fail at TV \(1/256\). This charges those particular rules. The complete pair is equally split within each XOR outcome by global complementation of the free named bits.

## Incumbents

* **Information bases.** The [packed proposal](packed-information-sets-on-surviving-sat-prism-shores.md) has at most two bases because \(M<3h\). Its unnormalized envelope mass is at least \((5/4)^h\) on each side before the scalar. Even arbitrary layers with disjoint bases and total column budget \(M\) yield at least \((9/8)^h\) by convexity of \(\log(1+2^{-b})\) and weighted average multiplicity below three. Dropping all intercell links bounds the true sum on each side by
\[
 Z^{s^2},\qquad
 Z=\sum_{i,j=0}^3 {3\choose i}{3\choose j} 2^{-4(i+j)+2ij}
   =3461/2048 <(9/8)^6.
\]
Thus even actual ground acceptance, after mixing with the two true scalars, decays exponentially. This calculation is for \(s\ge2\).
* **Syndrome trees.** Mark one unit carrier per nonapex vertex. Every binary join tree has an edge with at least \(h/3\) marked leaves on each side. For the first shore, join each ordered pair of opposite marks by a host path along the first mark's row and then the second mark's column, using any fixed within-cell routes. At least \(4s^4\) such paths exist. A host edge sees at most \(72s^3\), since a cell visited must be on the source row or destination column. Hence at least \(s/18\) host edges cross the induced vertex partition, and a greedy matching retains at least \(s/126\) of them. Each matched edge gives an independent common unit on the two sides from the triple \(x_i,x_j,x_i+x_j\). By [the dual cut-rank identity](packed-information-sets-on-surviving-sat-prism-shores.md) the same lower bound holds for the actual syndrome intersections. Omitting one link costs at most one matched edge. The earlier logarithmic-width guarantee therefore fails, including on arbitrary linear orders.
* **Matching and measured rank.** The [attained parity rank](attained-parity-rank-on-numbered-planar-prism-matchings.md) after individual unary components is \(M-h\) on the first side and \(M-1-h\) on the second. As before, both values of every independent tap are attained before extra equations. More generally project any linear two-use base with hidden wires and \(p\) additional independent parity equations onto the nine pair masks of each internal cell. The base projection is still a two-use system by contracting hidden edges. The actual projection is a direct sum of \(K_{3,3}\) cut spaces, each of check rank four. A nonzero restriction of a base check to a cell belongs to its cycle space and has weight at least four. Four independent restrictions would have at least sixteen entries and a sum of weight at least four. Since no column occurs more than twice, this requires \(16+4\le2\cdot9\), impossible. The independent extra equations can lower dimension by at most \(p\), so \(p\ge s^2\). This grants arbitrary hidden linear wires, with no claim about arbitrary nonlinear encodings.

## Verification

Signed code 1077cfc9. The [kernel and acquisition checker](../experiments/check_recovered_sparse_prism_cut_laws.py) verified 4,632 detailed-balance rows, 83,088 coupled inclusions and 500 shuffled linear frames on the recovered \(K_{3,3}\) and triangle. At grid side six there are 840 old edges. The two recovered branch widths are 16 at budget 14, and the packed certificate exceeds \(8.56\cdot10^{20}\). The receiver found 599 common masks and one extra. Twelve exact logical draws used twelve shared trials, checking every actual signed parity. Larger tests use genuine old ornament slots without materializing the microscopic repetitions.

Signed checker 491b61e2. [The two physical layouts](../experiments/check_two_shore_cut_draws_on_original_prism_clauses.py) tested the following separately from the asymptotic separation. The older tree and packed methods also cover both compact controls.

| Carriers | Observed physical pairs | Ground masses | XOR probability | Ground mass after one hostile observation change |
|---|---:|---:|---:|---:|
| \(K_{3,3}\) and triangle | 404 | 37,179 and 275,562 | \(17/143\) | 33,534 |
| One cell and its one-edge deletion, each with apex | 1,184 | 1,495,152 and 2,601,072 | \(3461/9482\) | 1,105,920 |

The first test encodes a \(3\)-by-\(3\) binary edge array by four independent rectangles, with at most three incidences per letter, and a separate ternary parity on the other shore. The executable recovers both graph presentations, using the prefix contest. The second uses shared coordinates. Each ground probability is within \(2^{-2000}\) of its full thermal value by the independent branch counts. The hostile sign leaves a feasible old sector and frustrates its common origin. The cut reader declines that input. The original counts certify feasibility.

| Test | Layout | One-layer clauses read | Repetition | Clauses scored per word | Sample loss | Repair loss |
|---|---|---:|---:|---:|---:|---:|
| Two graphs | Bare | 563,160 | 335 | 101,845,320 | 467,985 | 23,775 |
| Two graphs | Decorated | 741,000 | 335 | 134,007,000 | 532,906 | 28,731 |
| One cell | Bare | 844,740 | 487 | 221,906,700 | 1,074,201 | 101,175 |
| One cell | Decorated | 1,111,500 | 487 | 291,982,500 | 1,130,407 | 108,194 |

Each file was read from the complete signed one-layer print. The registered temperature used the exact repetition power and the independent scorer used repeated addresses. Full expanded lists were not materialized. Both samples and repairs were checked on actual observations. All repairs passed the original strict test. The distribution guarantee concerns the original sample, since repairing may change the named answer.
