# The original clause tilts in the numbered minimum-loss bound

Let $`D=2^{480}`$. For either registered printer, let $p$ and $q$ be the actual false- and true-gate polynomials at the native activity. Set $`H(p,q;g,e)=p^e q^{g-e}`$. For one literal old clause with $g$ gates and failure bit $v$, let $Z$ be the sum of $`H(p,q;g,e)`$ over its actual private assignments of gate loss $e$. The first three private values occur only for positive literals. The carry always occurs. Let $Z'$ use doubled raw activity in each gate polynomial. The following bounds hold at every setting of the three original input bits:
```math
 H(p,q;g,v)\le Z,\qquad DZ\le(D+1)5^v H(p,q;g,v),\qquad
 D^{g+1} Z'\le(D+1)^{g+1}16^g4^v Z .
```
The proof separately verifies $`D Z(4p,q)\le(D+1)4^v Z`$. Each nonminimal private assignment costs at least one additional gate failure. The physical odds obey $`(16D4^5)p\le q`$, which pays for all nonminimal assignments even after tilting. The minimum multiplicity lies between one and $5^v$. The warm-polynomial bounds are checked on both actual printer tables. [Literal clause inequalities](../lean/RobustLiteralClauseTilt.lean) · [Prior mathematical proof](pricing-original-clause-loss-in-the-gate-pressure-ratio.md)

For a fixed original word of loss $V$, let $W$ and $W'$ be its two products of clause factors, $m$ the number of clauses and $G$ the number of compiled gates. Then $`H(p,q;G,V)\le W\le(1+D^{-1})^m5^V H(p,q;G,V)`$ and $`W'\le(1+D^{-1})^{G+m}16^G4^V W`$. Each occurrence of an original site reads the same bit throughout these products. [Fixed-word theorem](../lean/RobustOldWordTilt.lean)

Choose a minimizing original assignment of loss $v$. Fix one true literal in each of its satisfied clauses, discarding duplicate site names. All remaining sites vary freely on a subcube of minimizers, with at most $m-v$ distinct pins. Write $Z,Z'$ for the sums of $W,W'$ over the original words. The actual odds satisfy $`5\cdot4^{249}p\le q`$. Applying this inequality to each higher loss and the finite power-mean inequality to the sum proves
```math
D^{1495m}(Z')^{249}\le (2^{4G+2v}Z)^{249}2^{m-v}5^v(D+1)^{1495m}.
```
This includes the cost of all nonminimal private assignments. [Minimizing-subcube moment](../lean/RobustMinimizingOldMoment.lean)

The numbered wire list consists of the common zero, every distinct original site used, the negation wire at each positive literal, and one carry per clause. The proof checks membership against the six signal positions of every compiled gate. All private lists are disjoint by their owning clause. Reordering distinct names preserves a full Boolean sum, and products on disjoint named lists can be summed independently. [Printed wire roster](../lean/RobustClauseRoster.lean) · [Finite named sums](../lean/FiniteNamedBitSums.lean)

For either native activity choice, fixing the common zero removes exactly one source bit. For each fixed original word, summing a private list gives its clause polynomial. The named-product identity therefore identifies $Z$ and $Z'$ above with the two centered wire sums $J(a,b)$ and $J(2a,b)$. This identity holds for every nonempty printed formula, including repeated original site names. Invoking the integer calibration and the physical transfer gives the following numbered mean bound. Let $h=4G+2v$, let $`s_C`$ count clean parity rows, and let $H$ count failed parity rows on a raw word $w$. For the full numbered mass $M(w)$ at the registered temperature,
```math
1491\cdot2^{125}\sum_w M(w)H(w)
\;\le\;\big[(1491h+6m+8v)2^{125}+1491s_C\big]\sum_w M(w).
```
The wire identity and the centered bound are unconditional. The physical theorem takes the MGG Poincaré inequality as an explicit premise and takes a minimizing original assignment as data. Computing that assignment remains open on unrestricted inputs. [Centered wire sums and numbered mean](../lean/RobustCenteredOldSum.lean)

Let $s$ be the number of parity rows. The six distinct attachment positions per gate inject into the printed hubs. Thus $`s\ge4240G`$, and the clean list has $`s_C=s-16G`$ rows. On the zero original word, every failed clause has three positive literals, giving $`2m+3v\le G`$. Each native mass is positive. The pointwise decoder gives the lower endpoint $h/s$ for the normalized mean. Using $s$ in place of $`s_C`$ in the upper endpoint gives a rational interval with half-width
```math
\frac{3m+4v}{1491s}+2^{-126}<2^{-22}.
```
Lean verifies both endpoints and the strict comparison on the actual lists. The three independent printed controls contained 15,840, 56,128 and 144,304 parity rows. [Numbered interval and strict radius](../lean/RobustNumberedMinimumInterval.lean)

Lean 4.19.0 revision 6caaee842e94 rebuilds the declarations at trust zero. The finite native-odds declaration uses no axioms. The centered identity, the centered minimum bound and the numbered physical mean report only `propext` and `Quot.sound`. An independent compiler replay checked 1,216 private assignments, 26 distinct gate profiles and 176 fixed-word comparisons. It also evaluated the full gate-failure histogram directly on centered wire cubes of sizes 32, 2,048 and 8,388,608. The last cube uses all eight signed clauses on a shared triple. Its attained minimum is one. Every histogram agreed with separate elimination over the original words. [Reproducer](../experiments/check_lean_original_clause_tilts.py)

    python3 -B experiments/check_lean_original_clause_tilts.py --lean /path/to/lean
