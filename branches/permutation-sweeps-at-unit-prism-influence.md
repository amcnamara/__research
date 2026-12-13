# Permutation sweeps at unit influence on a measured SAT prism

**Boundary check for [the four-valent receiver](four-valent-hubs-in-signed-prism-cut-laws.md), December 13 UTC.** On the same [numbered two-name problem](deciding-sat-from-two-unobserved-physical-names-of-a-planar-prism.md), allow either surviving indicator law to have arbitrary preferred signs on a simple three-vertex-connected \((3,5)\)-biregular graph. Impose this graph hypothesis on every surviving shore for the [dedicated receiver](../experiments/permutation_sweeps_at_unit_prism_influence.py). Keep the original single-indicator, unit net multiplicity and full-rank hypotheses on each one. The receiver finds both presentations and draws the requested bits exactly in expected polynomial time. A bounded running time for a fixed positive TV error follows by truncation. The degree-five experiment below uses a compact numbered input and the true repeated weight. The full repeated-clause scoring experiment is [at degree four](four-valent-hubs-in-signed-prism-cut-laws.md).

Grant the usual self-avoiding-tree approach on a supplied signed graph, including the log-odds derivative bound \(1/3\) for these edge factors. A two-level descendant bound here is \(2\cdot4/9<1\). Also grant the results on rapid mixing at equality under appropriate extra hypotheses in [Dyer, Goldberg and Jerrum, §4](https://algorithms.leeds.ac.uk/wp-content/uploads/sites/117/2017/09/dgj06a.pdf). We need a single exact update rule with an explicit bound on loss of dependence on **all** initial states. The random permutation proof below works on every signed deletion prefix and gives a common event even when every row of the eliminated chain has influence exactly one.

## Recovery and signs

Preserve the two original constants \(C_i\) when writing the affine indicator masses as \(C_i 2^{-\#\text{missed preferences}}\). Compute a basis of dependencies of the generator columns as in the [cubic reader](signed-cubic-cuts-in-the-two-unobserved-names-of-a-sat-prism.md). Enumerate weight-three cut supports by zero sums of three check columns and weight-five supports by matching sorted triples against disjoint pairs. Keep a support only if deleting it in the graphic representation leaves one matroid component.

Every vertex star survives, since the remaining edges are those of a two-vertex-connected graph. A cut with edges strictly on both sides splits the matroid after deletion. A cut with an independent side of size at least two has at least six crossing edges, by the minimum degree. Thus all surviving supports are precisely stars. Require one recovered triple and one recovered quintuple on every label, no parallel edges, and verify the full labelled incidence representation with its rank. These polynomial tests also make any additional accepted representation sufficient.

For a graph sample choose any subset of its edges. Keep the full vertex set and sum all degree-three-side vertices, including any that now have degree zero or one. Use weight two for a preferred edge outcome and one for its complement. The elementary factors and notation are [those of the parent](four-valent-hubs-in-signed-prism-cut-laws.md#identification-and-fixed-eliminations). At a retained hub let \(a\) and \(b\) count the incident summed vertices now of degrees two and three. For \(i\) ones among the \(a\) adjusted single uses and \(j\) among the \(2b\) adjusted double uses the conditional probability of one is
\[
 p_{ij}=\frac{t_{ij}}{1+t_{ij}},\qquad
 t_{ij}=(5/4)^{2i-a}(3/2)^{j-b}.
\]
A use adjusts a neighboring color by the XOR of the two edge preferences through the common low vertex. For either target bit the heat bath assigns probability at least \(32/275>1/9\), since \(a+b\le5\).

Let \(c_{vu}\) be the maximum change in this conditional at \(v\) on flipping the **single real neighbor** \(u\). First take separate adjacent differences for all uses. Telescoping gives an upper bound for \(\alpha_v=\sum_u c_{vu}\) even with identifications and inconsistent signs. At \(a+b\le4\) the bound is at most \(4/5\). At \(a+b=5\), in increasing \(a\), the values of \(a\max|\Delta_i p|+2b\max|\Delta_j p|\) are
\[
 1,\quad91/99,\quad12294/14945,\quad73/99,\quad157/245,\quad5/9.
\]
An absent direction contributes zero.

Equality therefore requires ten double uses, five adjacent low vertices of full degree. Write \(q_j\) for this one-parameter conditional. The largest adjacent increment \(1/10\) occurs only at \(j=4,5\), and the next largest is \(6/65\). Opposite uses of a real neighbor cancel in pairs in the count \(j\). A neighbor occurring three or more times with the same adjustment changes at least one noncentral increment when flipped. Thus each deficit from the separate-use bound is either zero or at least \(1/130\). In particular every strict row has \(\alpha_v\le 1-1/130\). For an equality row each of \(D\) distinct neighbors occurs \(m_u\in\{1,2\}\) times with a consistent adjustment, \(c_{vu}=m_u/10\), and \(5\le D\le10\).

## Uniform loss of uncertainty in a sweep

Use one uniform random permutation of the retained vertices per sweep, with an independent heat-bath coin at each update. A partial assignment has coordinates \(0,1,?\). Test a shared coin against the table on **every completion** of the uncertain neighbors. If all outcomes agree, keep that common bit. Otherwise write \(?\). This contains every trajectory started from a completion. At most \(2^{10}\) entries are needed. One common-denominator integer coin suffices for each table.

Let \(p\) bound every site's initial probability of being unknown, allowing dependence between sites but requiring independence of the fresh sweep. Even conditioned on any fixed order, the probability at each site stays at most \(p\) throughout. In fact the probability of a new unknown conditional on the current partial configuration is the range of the table on its completions. By telescoping this is at most
\[
 \sum_u c_{vu}\mathbf1_{\{u\ \text{unknown}\}} .
\]
Taking expectations proves the claim by induction. For a strict row this already gives final probability at most \((1-1/130)p\).

Fix an equality row \(v\). If every neighbor starts with unknown probability at most \(p/2\), use the event that \(v\) precedes all its neighbors. This has probability \(1/(D+1)\ge 1/11\), and on that order the expectation at \(v\) is at most \(p/2\).

Otherwise fix \(u\) with initial unknown probability at least \(p/2\). Restrict the permutation on the closed neighborhood of \(v\) to orders where \(v\) is third and \(u\) occurs later. This event has probability
\[
 \frac{D-2}{D(D+1)}\ \ge\ \frac4{55}.
\]
Fix any such order and initial status in which \(u\) is unknown. Among the unrefreshed neighbors let \(T\ge1\) be the number of unknown uses and \(f\) the number of known adjusted ones. These statuses stay unchanged until \(v\) updates. The two earlier neighbors have total multiplicity \(m\ge2\). Force both to adjusted zero or both to adjusted one, choosing between the two possibilities from this initial information. Each prescribed value is forced on the whole partial state by an interval of the fresh coin of probability at least \(1/9\). The two resets together therefore have probability at least \(1/81\), even with intervening updates elsewhere.

The conditional range at \(v\) after the resets is bounded by \(q_{k+T}-q_k\) for \(k=f\) or \(f+m\). At least one choice of \(k\) gives range at most \(T/10-1/130\). Indeed \(T\ge3\) includes a noncentral step. For \(T=2\) only start 4 can avoid such a step, and for \(T=1\) only starts 4 and 5 can. The two starts differ by at least two. Use this choice for the event. On it the telescoping estimate has **slack** at least \(1/130\), since the uncertain neighbors still have total influence \(T/10\).

For each fixed favorable order subtract this slack times the event probability from the expectation of the telescoping bound. For the other orders use the original bound. No conditioning of the latter expectation on failed resets is required. Every site is updated once, hence one whole sweep reduces the maximum unknown probability to at most \((1-\gamma)p\), where
\[
 \gamma=\frac4{55}\cdot\frac12\cdot\frac1{81}\cdot\frac1{130}
       =\frac1{289575}.
\]

Starting with every coordinate unknown gives at most \(n(1-\gamma)^t\) chance of any uncertainty after \(t\) independent sweeps of \(n\) retained sites. Each sweep preserves the required marginal because each individual update does. Use coupling from the past, doubling the number of sweeps and retaining all later random maps. Coalescence fixes the output for any earlier start. To see exactness, start at a deterministic remote time in the stationary law independent of those maps. Its output has that law and agrees with the terminating output whenever the shorter all-unknown run has already coalesced. The disagreement bound tends to zero. Summing the doubling tail gives \(O(\gamma^{-1}n\log(n+1))\) expected site updates. Finally sample the removed colors independently conditional on the retained ones.

All edge subsets use this same bound. Apply the [signed prefix comparison](signed-cubic-cuts-in-the-two-unobserved-names-of-a-sat-prism.md#keeping-both-normalizers), including \(C_i 2^{h_i}\) for \(h_i\) free coordinates, or its one-omission rejection when the two presentations agree up to a single sign after transport. Reinsert the old letter choices. This gives independent uniform draws over all \(g>0\) feasible logical ground words.

For \(N\) logical bits the registered weight obeys \(0<q\le 2^{-N}\). In the [thermal correction](../experiments/exact_draws_by_interval_refinement_on_mixed_prism_ports.py) mix a ground draw and a uniform logical word with ticket weights \(1\) and \(2^Nq\). On the uniform branch require feasibility and positive excess \(d\), accept with probability \(q^{d-1}\) and require two independent ground draws to agree. Restart both branches on any failure. The unnormalized contribution of each ground word is \(1/g\) and that of each excited word is \(q^d/g\). The first ticket alone succeeds with probability at least half. Sample the common-size physical fiber by elimination. This includes every positive-energy term without a supplied normalizer.

## Equality controls and the next degree

[The finite check](../experiments/check_unit_rows_on_signed_prism_incidence_stars.py) computes the odds table and checks identification of ten uses. List the group sizes in nondecreasing order and choose a minority-sign count independently for each group, complementing individual neighbor bits as needed. This gives 382 tests including ties between equally sized groups, with six unit rows. For those six rows the check enumerates the reset argument on 382,065 partial neighborhoods. It chooses the first two neighbors as a pair and tries every remaining status with at least one unknown. Consistent signs only relabel these statuses.

On thirteen points take all translates of \(\{0,1,4\}\) and \(\{0,2,7\}\) modulo thirteen. The two base triples account for all twelve nonzero oriented differences once. Thus every point pair occurs exactly once. Make points the hubs and triples the low vertices. Removing point zero and its six incident triples leaves twelve hubs of degree five, twenty low sites and sixty edges. Every retained row has ten distinct adjusted neighbors, with all ten one-use influences \(1/10\) for **any** signs. Before this removal each hub has twelve independent uses and row sum \(6/5\). Degree six defeats the row estimate. This calculation gives no hardness conclusion.

The twelve-hub graph passes three-vertex connectivity by direct test. Choose two disjoint chords \(p,q\) in the tested breadth-first tree presentation. Use negative signs on \(\{p,q\}\) and \(\{q\}\) respectively. Both shores are frustrated. The [previous slot construction](../experiments/check_signed_cubic_indicator_recovery.py) gives 150 old prism edges and 273 logical equations. Joining the two versions of the \(p\)-cycle lets a single changed RHS exchange the signs. Direct elimination on all \(2^{12}\) hub assignments at prefix lengths 0, 24, 45, 59 and 60 verified
\[
 12\cdot2^{11}\cdot5\cdot2\cdot2=491520
\]
conditional probabilities across the two shores and two inputs. The full counts give old XOR probabilities \(910020094/3830432197\) and \(973470701/3703530983\). Forty signed ground draws per input passed the complete syndrome. This test stops at the logical equations.

## Six hubs from numbered observations

[The physical check](../experiments/check_one_switched_sign_at_unit_prism_influence.py) takes six hubs \(\{\infty\}\cup\mathbb Z_5\), with \(\infty\) labelled 5, and ten low sites
\[
 A_i=(\infty,i,i+1),\qquad B_i=(i,i+1,i+3).
\]
Use the incidence graph. It has vertex connectivity three by direct test. Each pair of hubs belongs to exactly two triples. On one shore make just the incidences from \(B_i\) to \(i+3\) negative. On the other make every sign positive. In the signed version all pairs involving \(\infty\) and all consecutive pairs have relative sign zero, and diagonals have relative sign one. Both uses always agree. A common satisfying coloring would need every finite hub equal to \(\infty\), contradicting the diagonals. For either sign list, at any hub and for each neighbor one can set exactly two of the other four adjusted neighbors to one. The resulting influence is \(q_6-q_4=1/5\), and all six row sums equal one.

For each pair of hubs take the square through its two triples. Use the first fourteen squares in lexicographic pair order and a six-cycle on \(\infty,0,2\) using the first triple for each side in the displayed \(A\)-then-\(B\) order. These fifteen words have rank fifteen by elimination, equal to the cycle rank. All squares, including the omitted one, have even sign parity. The six-cycle has odd parity on the signed shore. Since every edge belongs to a square, no single-edge flip modulo a vertex switch explains this disparity. Indeed the reader's one-omission test declines, and the full signed prefix comparison is used.

Each incidence is used by at most two of the chosen squares and once by the six-cycle. Thus the thirty old edge positions, one scalar position and padding to thirty-six old edges suffice. Couple the two six-cycle checks, exactly as in [the signed slot construction](signed-cubic-cuts-in-the-two-unobserved-names-of-a-sat-prism.md). Changing one observed pair parity among 2,234 disjoint pairs of named bits exchanges the two sign lists at fixed addresses. The four-valent receiver declines. The earlier branch reader with width allowance sixteen and the packed reader both handle this compact input.

At \(R=943\) the physical reader uses the exact effective repetition weight and all the original one-layer names. The bare file has 1,689,480 clauses and queries names 878325 and 930552. The decorated file has 2,223,000 clauses and queries 1023918 and 1187463. The old masses include the unequal scalars. Direct enumeration of all \(2^{15}\) letters per shore agrees with the independent sum over \(2^6\) hub colors after dividing out the global complement and restoring the factor \(2^{-30}\). The branch reader independently counts all four physical outcomes, including their fiber sizes. Each XOR class splits equally.

| Sign lists in order | First ground mass | Second ground mass | Ground XOR probability | Bare one-layer completion loss | Decorated one-layer completion loss |
|---|---:|---:|---:|---:|---:|
| Signed, positive | 1,721,868,840,000 | 6,699,145,955,625 | \(64/313\) | 8,393 | 8,294 |
| Positive, signed | 2,233,048,651,875 | 5,165,606,520,000 | \(83/275\) | 8,345 | 8,342 |

The normalized positive-temperature XOR lies within \(2^{-2000}\) of the displayed ground value in all four cases. A common estimate ignoring the changed RHS misses TV \(1/256\) on at least one input. Each draw used the full prefix comparison and thermal correction. A separate deterministic completion from the drawn exterior kept the observed pairs, query and pins, and its literal loss agreed with the completion routine. This last step checks the one-layer files only. It does not test repeated physical losses or draw a Gibbs law on all private names.

Run [the incidence test](../experiments/check_unit_rows_on_signed_prism_incidence_stars.py) and [the numbered test](../experiments/check_one_switched_sign_at_unit_prism_influence.py) with Python and NetworkX. The result concerns exact normalized draws under the stated indicator restrictions. It leaves the general two-name question open.
