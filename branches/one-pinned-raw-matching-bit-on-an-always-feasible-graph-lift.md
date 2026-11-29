# A single raw bit on an always-feasible pinned graph lift

From a nonempty proper 3-CNF formula we can print a connected linear tripartite four-row lift of maximum physical occurrence six, a set of pins on individual raw bits, and one further site \(v\). In the uniform law on raw words obeying the pins whose parity-error rows form a matching, the probability \(p=\Pr[x_v=0]\) satisfies
\[
 p\le 1/14 \quad\text{on a satisfiable input},\qquad
 p\ge 16/33 \quad\text{on an unsatisfiable input}.
\]
Both printed sources have a perfect ordinary assignment and nonempty conditioned support. A polynomial-time additive-\(1/8\) estimate on this family with bounded error would therefore put SAT in BPP classically, or in BQP with a uniform quantum implementation. A classical bounded-error implementation also gives one-sided SAT search by self-reduction. The required estimate is an additional algorithmic premise. [Pinned cover law](vertex-covers-in-pinned-four-row-explanations.md) · [Compiler and checks](../experiments/one_pinned_matching_bit_from_a_graph_join.py)

## Putting a competing independent set on a known scale

Use the occurrence graph of the formula. Make a vertex for each literal occurrence, put a triangle on each clause and join conflicting occurrences of the same variable. If there are \(\ell\) clauses and \(n=3\ell\) vertices, an independent set has size at most \(\ell\). Size \(\ell\) is equivalent to satisfiability since the selected literals can all be made true. This graph has no isolated vertices.

Set \(b=n+8\). Replace each vertex by \(b\) independent clones and replace each original edge by a complete bipartite graph between its clone sets. An independent set of clones projects onto an independent set \(I\) of the occurrence graph, with exactly \(B^{|I|}\) lifts for \(B=2^b-1\). Let \(Z=\sum_I B^{|I|}\). Add a competing set of \(q=b\ell-3\) independent vertices and join each of them to every clone. The independent sets of the joined graph lie entirely on one side, with the empty set common to both. For a specified competitor its inclusion probability in a uniform independent set is exactly
\[
 p=\frac{2^{q-1}}{Z+2^q-1}.
\]
On YES, \(Z\ge B^\ell\ge 2^{b\ell}(1-\ell 2^{-b})\ge7\cdot2^q\). On NO, \(Z\le 2^nB^{\ell-1}\le 2^q/32\). Substitution gives the stated bounds. The graph and its clause lift have polynomial printed size.

## Reading the bit

Use the graph lift with its three ordinary port pins per edge. Complementing its uniformly distributed vertex cover gives a uniform independent set. In the construction \(w_i=d_i+d_*\) indicates cover membership, with \(d_*\) the common twin difference in the root module. The two choices of \(d_*\) have equal multiplicity for every fixed cover. At one root port the reference site is already pinned to one. Pin its mate to one as well. This fixes \(d_*=0\) and halves every cover multiplicity. At the competitor's endpoint of an incident edge the reference site is pinned to zero. Its unpinned mate therefore equals \(w_i\) and is zero exactly when that competitor belongs to the independent set. Every graph permits the all-vertex cover, so every set of pins used in this reduction is feasible.

A bounded-error estimate with additive error \(1/8\) can be compared with \(1/4\). Independent approximate bit draws whose zero probability is within \(1/8\) of \(p\) also suffice by constant repetition. A randomized SAT decision algorithm of this kind gives an RP algorithm: amplify its success at each variable restriction, construct an assignment by the usual SAT self-reduction, and verify it against the original clauses. Conversion of restricted SAT instances back to proper 3-CNF has polynomial cost. A deterministic estimate with this error gives \(\mathrm P=\mathrm{NP}\). For the quantum case, \(P=BQP\) would turn an established BQP estimator into a deterministic decision algorithm for SAT. This note supplies the reduction; constructing the estimator remains open.

The checker compared both raw-word counts and distinct-list counts with the readout formula on nine small joined graphs using 2,128 actual signed clauses. At the stated amplification, two eight-clause formulas give probabilities \(0.0008665511\) and \(0.4999998212\). The first has a repeated clause. The second forbids all eight assignments of three variables. These two probabilities were computed from the original graphs' exact independence polynomials. The sampled law conditions on the raw error matching and the specified pins. An ordinary passing word and a sample from the full unconditioned Gibbs law have different guarantees.
