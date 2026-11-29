# Minimal unsatisfiable cores and exact native output menus

For an arbitrary finite shared signed source \(F\), an unsatisfiable subfamily of either numbered five-row print must fully enforce an unsatisfiable source subfamily at **each** value of the common anchor. The two choices can differ. Each enforced source row costs five specified numbered rows at the chosen orientation. Consequently the minimum unsatisfiable subformula size is exactly \(10\mu(F)\) when \(F\) is unsatisfiable. This gives the exact unlimited-degree endpoint of the polynomial readout theorem and a finite minimax formula at every randomized output budget. [Polynomial readouts for an actual failed clause](batched-polynomial-queries-for-a-genuinely-failed-clause.md)

## What survives arbitrary row deletion and weighting

Use zero-based positions inside each physical block and \(d=5\) in the bare print, \(d=7\) in the decorated print. For anchor \(a\in\{0,1\}\) put
\[
                    K_{i,a}=\{a,\ d+a,\ 2d+a,\ 3d+a,\ 3d+2+a\}
\]
in block \(i\). The two sets of five are disjoint, as are positions in different numbered blocks. When source row \(i\) is false, every setting of this block's private bits fails at least one member of \(K_{i,a}\). Each individual member can occur as its **only** failed row, even when the whole block is retained. These are the five single-jump or final-pad completions of the local failed-row theorem. When source row \(i\) is true the whole block admits a passing completion with either anchor. All claims below use the actual row numbering and the privacy of the block variables after the shared source and anchor have been fixed. [Five single-failure completions, signed 927766f4](naming-a-failed-private-row-after-an-original-clause-fails.md) · [Pointwise minimum for every source word](sat-loss-at-five-row-private-junctions.md)

For arbitrary nonnegative weight \(c_v\) on each **individual** numbered row, the minimum total weight lost, at fixed source word \(x\) and anchor \(a\), is
\[
                \sum_{i:\,x\ \mathrm{fails}\ C_i}\ \min_{v\in K_{i,a}}c_v .
\]
The lower bound follows from the compulsory failure in each relevant five-set. To attain it, choose the single-failure completion at a least-weight row in each false block and a passing completion in each true block. With a free anchor minimize the displayed sum over the two **global** choices. Nonnegative weights allow all other failed rows to be ignored in the lower bound.

In particular, if \(S\) is any set of retained numbered positions, fixing the anchor and existentially eliminating the private bits leaves exactly the conjunction of the original clauses indexed by
\[
                     I_a(S)=\{i:K_{i,a}\subseteq S\}.
\]
Take the weights to be the indicators of \(S\). This is an equality of projected predicates on every old word, including unsatisfying ones. Thus \(S\) is unsatisfiable precisely when both \(F[I_0(S)]\) and \(F[I_1(S)]\) are unsatisfiable.

**Theorem 1.** Every inclusion-minimal unsatisfiable numbered subfamily is obtained uniquely by choosing an **ordered pair** of inclusion-minimal unsatisfiable source subfamilies \(A_0,A_1\), and retaining exactly \(\bigcup_{a,i\in A_a}K_{i,a}\). Indeed an extra position outside the completed five-sets can be removed, and a redundant source clause in one orientation allows a row of its set to be removed. Conversely deletion of any position from the displayed union restores a witness at its orientation by source minimality and the projection identity. Hence a formula with \(s_{\min}\) distinct minimal unsatisfiable subfamilies has \(s_{\min}^2\) such numbered subfamilies, including when source clauses are indexed repeats. With nonnegative row purchase costs the cheapest unsatisfiable subformula costs
\[
        \sum_{a=0}^1\;\min_{A:\ F[A]\ {\rm unsatisfiable}}
                            \sum_{i\in A}\ \sum_{v\in K_{i,a}}c_v .
\]
For unit cost this is \(10\mu(F)\). The minimum retained cost here and the minimum failed weight above optimize different quantities.

## General arbitrary-field-output endpoint

Allow one round to return \(k\) field symbols and any polynomial up to the number of input bits in degree. Every function from the input cube to one field symbol now has a multilinear representative. At \(T\) rounds put \(M=p^{kT}\). For a fixed random tape the reader has at most \(M\) output indices. Conversely, for a fixed menu of at most \(M\) rows, take the first genuinely failed member if there is one and any menu member otherwise. Its index can be returned in \(kT\) base-\(p\) digits by nonadaptive queries. Hence for any unsatisfiable formula the exact deterministic or zero-error randomized number of rounds is \(\lceil\log_{p^k}\mu(F)\rceil\); for its full numbered print it is \(\lceil\log_{p^k}(10\mu(F))\rceil\). A perfect randomized strategy on a finite cube has a random tape correct on the entire cube. The queries here measure degree and information; the unrestricted Boolean lookup may have a large description.

For bounded error the optimal worst-word success is the maximum, over distributions on menus of at most \(M\) rows, of the minimum probability that the menu contains a failed row. Adaptive field questions cannot improve this value. For either five-row print the following exact game involves only the **original** words and row indices.

Cap \(M\) at \(10m\), where \(m\) is the number of source rows, and write \(M=5b+s\), \(0\le s<5\). The reader chooses a distribution on a set \(T\) of \(b\) distinct pairs \((i,a)\) and, when \(s>0\), one extra pair \(e\notin T\). Against an old word \(x\) and anchor \(a\), set \(D(x,a)=\{(i,a):x\text{ fails }C_i\}\). The payoff is
\[
 {\bf1}_{T\cap D(x,a)\ne\varnothing}
  +{\bf1}_{T\cap D(x,a)=\varnothing}\,\frac{s}{5}\,{\bf1}_{e\in D(x,a)},
\]
with the last term absent at \(s=0\). Maximize the minimum expected payoff over all \((x,a)\). This finite linear program gives the exact physical minimax success for any source, width mode and integer budget. It also defines the endpoint when the menu capacity is specified directly rather than as a power of \(p^k\).

To prove it, at fixed \(x,a\) the adversary can realize *any* one chosen failing member of \(K_{i,a}\) for each false source clause and no other failures. Every physical assignment contains a failure in each such set. Monotonicity of the menu-hit event therefore allows the adversary to be restricted to these realizable single choices. Only five-set positions can help, and independently permuting their five labels in each oriented block preserves this game. Symmetrize the reader's menu, filling unused places up to the cap. Conditional on its counts \(j_u\in\{0,\dots,5\}\) in all oriented blocks \(u\), choose uniform subsets independently. Its miss probability against any single-choice witness at fixed \(D=D(x,a)\) is
\[
                              \prod_{u\in D}(1-j_u/5).
\]

If two counts are strictly between zero and five, vary them oppositely with fixed sum up to the two integer endpoints where at least one saturates. Randomize between those endpoints so the expected change is zero. For each \(D\), the displayed product is affine in the change if at most one varying count belongs to \(D\), and concave if both do. Its mean can only decrease. Iterate to get \(b\) full five-sets and at most one partial set of size \(s\), improving the performance on every \(D\) at once. Conversely that budget is realized by retaining all five positions of each full set and a uniformly random \(s\)-subset of the remaining one. The fractional coefficient in the payoff uses exactly \(s\) additional positions in every draw. The project lead independently checked this rounding argument.

On the eight rows forbidding all eight corners of one proper triple, every old word fails exactly one source row. Each of its ten oriented positions is the sole failing numbered row on some complete word. Thus all 80 singleton failures are separately attainable, and every word fails at least one of these 80 positions. The exact worst-word menu success is \(\min(1,M/80)\), attained by a uniform size-\(M\) subset, or by a random cyclic shift of an interval of that length. This is a label-budget result with arbitrarily powerful field questions. The local private-bit extraction theorem measures coordinate probes to one already identified failed block.

## Finite controls

    python3 -B experiments/check_oriented_source_cores_in_a_native_output_menu.py

Direct enumeration gives 3,588,096 literal row evaluations and 1,920 weighted block optima. A second connected source has all eight signed corners on \((1,2,3)\) and on \((1,2,4)\). Among its \(65{,}536\) retained source subfamilies there are sixteen inclusion-minimal unsatisfiable cores. Each full printer has the predicted 256 minimal cores of size 80. The checker tests 40,960 deletions from their literal supports across the two printers, 17,920 conditional satisfiability projections and 64 independently priced minimum-core decompositions. Exact rational endpoint rounding strictly improves 640 tested miss probabilities and preserves 8,576 others. The proper eight-corner fixture realizes all 81 integer success endpoints. [Projection and rounding routines](../experiments/oriented_source_cores_in_a_native_output_menu.py) · [Independent literal and menu checks](../experiments/check_oriented_source_cores_in_a_native_output_menu.py)
