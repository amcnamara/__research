# Pricing cycles and dominoes in physical SAT conflict components

An autarky of the maximum-service physical word can remove a three-connected body of unbounded treewidth before the separator budget is tested. The signed four-port bodies have exact residual deficiency zero even when every initial maximum-service word misses a positive fraction of the original ternaries. [Three-connected sources and paid words](a-physical-sat-autarky-on-a-three-connected-grid-of-conflict-roots.md)

The measured two-variable boundary service handles a biconnected source with a linear one-site matching obstruction. On the fully shared sixteen-tile print its four-corner tables require 91 indexed copies, with largest post-pin deficiency three. [Original signs, exact prices and both native words](two-terminal-sat-words-on-biconnected-five-neighbor-sources.md)

The positive-loss encoding now also admits a connected component with linear global deficiency when the measured pinned blocks remain affordable. The twelve-tile source gave zero in both orientations of both printers and the terminal-frustration control had exact old minimum one. [Indexed conditional solver](indexed-maxsat-prices-at-separating-variables-of-a-physical-sat-word.md) · [Connected sources](connected-six-use-sat-words-with-linear-global-matching-deficiency.md)

For positive-loss backtracing a third six-vertex graph requires an indexed cycle. Duplicating the prohibition at a complete three-by-three graph missing one edge pays the exact two-demand physical repair. The difference changes all three gate bits and improves both native words on a thirteen-puncture source. [Local proof](exact-positive-loss-at-a-six-use-physical-sat-root.md) · [Gate test](two-underpriced-roots-change-the-best-physical-sat-word.md)

For each consistently aligned root of a five-neighbor repeated-pair SAT source, put an edge between two of its terms when they require opposite values at the same physical site. Assume that a cell's four options belong to distinct roots. For at most **six** uses per root, an ordinary CNF encoding with a model backtrace has an exact indexed maximum deficiency. Match cells only to the connected conflict components that reduce to one vertex by pendant and false-twin deletion. If a largest such matching leaves \(k\) cells exposed, the ordinary maximum deficiency is exactly \(k\). An arbitrary number of the other components can occur. The count of those components contributes no separate additive term.

Consequently on every satisfiable input with \(k\le c\log(m+1)\) in each independent component, the existing ordinary backtrace computes a perfect physical old word in deterministic polynomial time for fixed \(c\), where \(m\) counts active cells. Under the published complete numbered signed-twin assumptions this word gives a zero-loss native candidate. The general reader has a guarded fallback on inputs outside its budget. At five uses all local components are reducible. At six the nonreducible cases below occur on actual signed physical terms. [Five-use theorem, including the tree converse](preserving-matching-deficiency-in-physical-sat-conflict-trees.md) · [Exponential parameter dependence and physical backtrace](backtracing-sat-words-at-growing-physical-matching-deficiency.md)

## A local formula and the exact maximum over clause subsets

In each connected incompatibility graph repeatedly remove a pendant vertex or one of two nonadjacent vertices with identical open neighborhoods. On the final graph use a variable \(x_i\) for each remaining term and add \(\neg x_i\lor\neg x_j\) for every remaining edge. A subset can be made true exactly when it is stable. A one-vertex graph is the special case with no edge clauses. Restore a false twin with the same literal as its twin. When restoring a pendant at a term with current label \(L\), make the old term's label a fresh \(z\), the pendant's label \(\neg z\), and add \(\neg z\lor L\). This attaches one leaf edge to the local graph on Boolean variables. Either operation preserves the stable-selection property and the number of independent cycles. This direct encoding works at arbitrary aligned degree.

More generally suppose connected component \(j\) is represented by a connected graph on \(t_j\) ordinary variables, with \(e_j\) binary auxiliary clauses, one per graph edge, and one literal as the label of each term. Set \(r_j=e_j-t_j+1\). Let \(\delta_0\) be the matching deficiency of the cells when they may use only components with \(r_j=0\). Make one primary ordinary clause per cell from its four labels. Its union with all auxiliary clauses has indexed maximum deficiency

\[
     \Delta = \delta_0 + \sum_j (r_j-1)_+ .
\]

To prove the upper bound, match as many primary clauses as possible to distinct tree components. Inside each such tree orient edges away from the chosen label's variable, and match the edge clauses to their children. In a tree with no owner use any starting vertex. In a component containing a cycle choose a spanning connected unicyclic subgraph. Orient its cycle cyclically and the other edges away from that cycle. Each variable receives exactly one edge and is thus matched to its own auxiliary clause. The \(e_j-t_j\) remaining auxiliary clauses in that component account for the displayed sum.

For the reverse bound start with **every** auxiliary clause from **every** cyclic component. All its variables occur, and its surplus is \(e_j-t_j\). Add a set of primary clauses attaining the tree-only Hall deficiency, and all auxiliary clauses of the trees touched by that set. Each touched tree supplies \(t_j\) neighboring variables and \(t_j-1\) auxiliary clauses. A touched singleton tree supplies its variable through its primary occurrence. The resulting clause subset has exactly the asserted surplus. Set-based duplicate removal can only decrease this indexed value.

Selecting a true primary literal in any ordinary model gives a physical word by taking the indicated service terms. All selected terms in a component form a stable subset. Distinct components have no contradictory physical literal, including where a physical name is shared with agreeing sign. Complete the repeated pairs by their true four-corner minimum. [Compiler and local cycle counts](../experiments/ordinary_sat_from_five_neighbor_conflict_components.py) · [Received-word entries](../experiments/physical_words_from_logarithmic_sat_matching_deficiency.py)

## The two residual graphs at six uses

Consistent alignment makes the conflict graph bipartite. After pruning, a nontrivial residual has minimum degree at least two and no repeated neighborhoods. On a shore of size two every opposite vertex would have both neighbors, giving twins. A residual on at most six vertices therefore has two shores of size three. Its missing edges in \(K_{3,3}\) form a matching. At least two must be missing to avoid repeated full neighborhoods. Three missing edges give an induced six-cycle, and two give the domino, two squares sharing an edge. There is no smaller residual. The direct stable-set clauses already give \(r_j=1\) on the six-cycle.

For the domino write \(p,n\) for the adjacent degree-three vertices, and label the other two opposite pairs by \(x,-x\) and \(y,-y\) on their respective remaining matching edges. Assign \(p,n\) fresh labels \(P,N\). Add the four binary clauses

\[
  (\neg P\lor x),\quad(\neg P\lor y),\quad
  (\neg N\lor\neg x),\quad(\neg N\lor\neg y).
\]

A selected \(P\) can be made true precisely when the selection permits \(x=y=1\), and \(N\) requires \(x=y=0\). Unselected center labels may be false. Together with the two opposite pairs this realizes all and only the stable selections of the domino. The four auxiliary edges form a four-cycle on four variables, giving \(r_j=1\). The direct seven-conflict encoding would have \(r_j=2\).

The cyclic representations are optimal in the stated local binary class. A connected representation with \(r_j=0\) would be a tree. The leaf-pruning converse shows its incompatibility graph must reduce by pendant and false-twin deletions. Both residuals violate that condition. Since every such component needs at least one cycle and the constructions attain one, the formula for \(\Delta\) is minimal for indexed encodings with one literal per term, one primary clause per cell and a separate connected graph of binary auxiliary clauses per component. Other choices of representation or preprocessing have their own parameters.

All 271 connected graphs on the tested labeled six-port bipartitions were checked against all 17,344 requested subsets. There were 18 labeled dominoes and six six-cycles. Both shapes also passed 327,680 clause-subset comparisons over all private cell options. A larger cube control had \(r=5\) and matched the displayed formula including its four compulsory exposed auxiliary clauses. [Finite local and indexed checks](../experiments/check_clause_deficits_at_cyclic_sat_conflict_components.py)
