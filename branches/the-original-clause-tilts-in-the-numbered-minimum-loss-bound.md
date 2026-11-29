# The original clause tilts in the numbered minimum-loss bound

Let $D=2^{480}$. For either registered printer, let $p$ and $q$ be the actual false- and true-gate polynomials at the native activity. Set $H(p,q;g,e)=p^e q^{g-e}$. For one literal old clause with $g$ gates and failure bit $v$, let $Z$ be the sum of $H(p,q;g,e)$ over its actual private assignments of gate loss $e$. The first three private values occur only for positive literals. The carry always occurs. Let $Z'$ use doubled raw activity in each gate polynomial. The following bounds hold at every setting of the three original input bits:
\[
 H(p,q;g,v)\le Z,\qquad DZ\le(D+1)5^v H(p,q;g,v),\qquad
 D^{g+1} Z'\le(D+1)^{g+1}16^g4^v Z .
\]
The proof separately verifies $D Z(4p,q)\le(D+1)4^v Z$. Each nonminimal private assignment costs at least one additional gate failure. The physical odds obey $(16D4^5)p\le q$, which pays for all nonminimal assignments even after tilting. The minimum multiplicity lies between one and $5^v$. The warm-polynomial bounds are checked on both actual printer tables. [Literal clause inequalities](../lean/RobustLiteralClauseTilt.lean) · [Prior mathematical proof](pricing-original-clause-loss-in-the-gate-pressure-ratio.md)

For a fixed original word of loss $V$, let $W$ and $W'$ be its two products of clause factors, $m$ the number of clauses and $G$ the number of compiled gates. Then $H(p,q;G,V)\le W\le(1+D^{-1})^m5^V H(p,q;G,V)$ and $W'\le(1+D^{-1})^{G+m}16^G4^V W$. Each occurrence of an original site reads the same bit throughout these products. [Fixed-word theorem](../lean/RobustOldWordTilt.lean)

Choose a minimizing original assignment of loss $v$. Fix one true literal in each of its satisfied clauses, discarding duplicate site names. All remaining sites vary freely on a subcube of minimizers, with at most $m-v$ distinct pins. Write $Z,Z'$ for the sums of $W,W'$ over the original words. The actual odds satisfy $5\cdot4^{249}p\le q$. Applying this inequality to each higher loss and the finite power-mean inequality to the sum proves
\[
D^{1495m}(Z')^{249}\le (2^{4G+2v}Z)^{249}2^{m-v}5^v(D+1)^{1495m}.
\]
This includes the cost of all nonminimal private assignments. [Minimizing-subcube moment](../lean/RobustMinimizingOldMoment.lean)

The numbered wire list consists of the common zero, every distinct original site used, the negation wire at each positive literal, and one carry per clause. The proof checks membership against the six signal positions of every compiled gate. All private lists are disjoint by their owning clause. Reordering distinct names preserves a full Boolean sum, and products on disjoint named lists can be summed independently. [Printed wire roster](../lean/RobustClauseRoster.lean) · [Finite named sums](../lean/FiniteNamedBitSums.lean)

Lean 4.19.0 revision 6caaee842e94 rebuilds these statements at trust zero. The finite native-odds declaration uses no axioms. The clause and fixed-word bounds report only propext and Quot.sound. The independent compiler replay enumerates 1,216 private assignments, 26 distinct gate profiles and 176 fixed-word comparisons, with original optima zero and one. Run the following command from the repository root with Python 3.12 or later and NetworkX. [Reproducer](../experiments/check_lean_original_clause_tilts.py)

    python3 -B experiments/check_lean_original_clause_tilts.py --lean /path/to/lean

The remaining identity evaluates the centered numbered-wire sum using these original and private lists. The physical comparison retains the explicit MGG Poincaré premise.
