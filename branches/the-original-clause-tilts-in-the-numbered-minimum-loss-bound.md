# The original clause tilts in the numbered minimum-loss bound

Let $D=2^{480}$. For either registered printer, let $p$ and $q$ be the actual false- and true-gate polynomials at the native activity. Set $H(p,q;g,e)=p^e q^{g-e}$. For one literal old clause with $g$ gates and failure bit $v$, let $Z$ be the sum of $H(p,q;g,e)$ over its actual private assignments of gate loss $e$. The first three private values occur only for positive literals. The carry always occurs. Let $Z'$ use doubled raw activity in each gate polynomial. The following bounds hold at every setting of the three original input bits:
\[
 H(p,q;g,v)\le Z,\qquad DZ\le(D+1)5^v H(p,q;g,v),\qquad
 D^{g+1} Z'\le(D+1)^{g+1}16^g4^v Z .
\]
The proof separately verifies $D Z(4p,q)\le(D+1)4^v Z$. Each nonminimal private assignment costs at least one additional gate failure. The physical odds obey $(16D4^5)p\le q$, which pays for all nonminimal assignments even after tilting. The minimum multiplicity lies between one and $5^v$. The warm-polynomial bounds are checked on both actual printer tables. [Literal clause inequalities](../lean/RobustLiteralClauseTilt.lean) · [Prior mathematical proof](pricing-original-clause-loss-in-the-gate-pressure-ratio.md)

For any fixed original input word, multiply the clause factors on the actual clause list. If $m$ counts clauses, $G$ is the length of the compiled gate roster, and $V$ is that word's original loss, the same three conclusions hold for the product $W$ with $g,v$ replaced by $G,V$, the normalization scale replaced by $D^m$, and the warm scale replaced by $D^{G+m}$. The original site values are a single shared function throughout the product. [Fixed-word theorem](../lean/RobustOldWordTilt.lean)

Lean 4.19.0 revision 6caaee842e94 rebuilds these statements at trust zero. The finite native-odds declaration uses no axioms. The clause and fixed-word bounds report only propext and Quot.sound. The independent compiler replay enumerates 1,216 private assignments, 26 distinct gate profiles and 176 fixed-word comparisons, with original optima zero and one. Run the following command from the repository root with Python 3.12 or later and NetworkX. [Reproducer](../experiments/check_lean_original_clause_tilts.py)

    python3 -B experiments/check_lean_original_clause_tilts.py --lean /path/to/lean

The next step connects the sum of these products over original words to the centered numbered-wire sum and charges the original minimizing subcube in that sum. The complete physical comparison has an explicit MGG Poincaré premise.
