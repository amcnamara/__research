# The exact dyadic inversion cost of proper SAT permissions

For every \(j\ge15\), deterministic search on the full positive proper-3-SAT permission cube of \(n=2^j\) named variables costs **exactly \(3j-2\) shared NOT gates** at unrestricted gate count. A zero input permission requires its signed ternary clause, and a one allows that clause to be omitted. The circuit must return the \(n\) ordinary assignment bits on every satisfiable input. Only the decreasing-triple restriction in the lower bound has an easily computed witness. [Previous unrestricted rank upper and asymptotic bounds](named-sat-witnesses-on-clause-permissions-and-binary-lists.md)

Write \(D(n)=1+n+\binom n2+\binom n3=(n^3+5n+6)/6\). The earlier upper has \(\lceil\log_2 D(n)\rceil\) inversions. For each required clause take its degree-three multilinear indicator of failure over \(\mathbb F_2\). Any assignment annihilating their span satisfies the input. Removing permissions only enlarges that span. At fixed dimension along a comparable pair the span stays the same. The clipped codimension rank merges a full-dimensional infeasible span with the adjoining level, on which infeasibility can still be reported by zero. Positive extensions of a fixed-priority witness within the ranks and a shared binary rank decoder prove the bound. This argument allows arbitrarily large positive circuits. For \(n\ge4\), \(D(n)\le n^3/4\).

## A positive projection with almost all the old triples

Use an \(a\)-by-\(b\) array of original variables \(X_{ij}\). Three labelled choices each select one row and one column. Their row indices must be distinct. Every occupied cell must equal one of the three selected intersections. This uses the row/column representation in Chen’s product encoding of at-most-one. Here the objects counted in the lower bound are the actual cell support triples, with all role and clause-splitting names included in the total \(n\). Recent smaller cardinality encodings address different clause and propagation objectives. [Chen, Section 2](https://www.it.uu.se/research/group/astra/ModRef10/papers/Jingchao%20Chen.%20A%20New%20SAT%20Encoding%20of%20the%20At-Most-One%20Constraint%20-%20ModRef%202010.pdf) · [Krapivin, Przybocki and Subercaseaux, SAT 2026](https://doi.org/10.4230/LIPIcs.SAT.2026.23)

For each role \(h=1,2,3\) supply one-hot vectors \(r_{hi},c_{hj}\). Use all pairwise exclusions and one long positive disjunction per vector. A disjunction of length \(k>3\) splits into \(k-2\) proper ternaries via \(k-3\) new names. At a one-hot input each split bit is uniquely determined, since the prefix before the sole true literal propagates in one direction and the empty suffix propagates in the other. Shorter clauses take one or two of three fixed false pads. The seven clauses enforcing these pads are included. Pairwise exclusions also prevent two roles selecting the same row.

Each row has a helper \(t_i\) with clause \((\neg t_i\lor r_{1i}\lor r_{2i})\). For each cell require \((\neg X_{ij}\lor t_i\lor r_{3i})\). For all roles add both clauses

\[
 (\neg r_{hi}\lor\neg c_{hj}\lor X_{ij}),\qquad
 (\neg r_{hi}\lor\neg X_{ij}\lor c_{hj}).
\]

Thus an occupied cell belongs to a selected row, and within that row its value is exactly the corresponding column flag. Conversely, any triple in three distinct rows gives a complete assignment by ordering its three cells among the roles, setting the six one-hot flags, taking \(t_i=r_{1i}\lor r_{2i}\) and filling the splitter prefixes. Those six role orders are all the complete extensions of the triple. A forbidden same-row triple has none. In the \(3\times2\) check, removing one backward column clause admits a fourth original true cell. Both implications matter to the inversion lower. [Literal compiler and full assignment constructor](../experiments/three_named_cells_in_a_proper_sat_permission_grid.py) · [Lean checks of both cell directions](../lean/ThreeRolesInAPermissionGrid.lean)

The number of names is

\[
 n_0=ab+3+4a+3b+3(a-3)_++3(b-3)_+.
\]

For as many as \(n-n_0\) additional declared names, add one negative pin per name with two false pads. The sign and name count is then the same as in the upper bound. At \(a=b\ge3\), \(n_0=a^2+13a-15\), using \(O(a^2+n-n_0)\) fixed proper clauses. There are exactly \(M=\binom a3 b^3\) different original support triples.

On the complete permission input fix all the displayed background clauses required. For each of the \(M\) triples \(T\), independently expose the input permission on its all-negative signed clause. All other clauses may be omitted. These are constants and positive copies of actual individual permissions. A successful output contains the three cells of an enabled triple, regardless of its auxiliary bits, and each enabled triple has full extensions. Starting with all permissions enabled, disable the reported triple until a single triple remains. These are \(M\) satisfiable inputs and \(M-1\) actual single-coordinate deletions. Every step forces a different weight-three projection. Within one fixed NOT signature all output bits descend along this descending chain, so two different successful projections cannot share an interval. The terminal report also occupies a level. This proves \(2^q\ge M\) for the deterministic selector. [Shared gate signature argument](../lean/MatchingWitnessInversions.lean)

## Integer crossing and finite input

Choose the greatest square with \(a^2+13a-15\le n\). In particular \(a\ge\lfloor\sqrt n\rfloor-7\). For \(n\ge2^{16}\),

\[
    M\ge(a-2)^6/6\ge(\sqrt n-10)^6/6>n^3/8.
\]

The last strict inequality follows from \((1-10/\sqrt n)^6\ge1-60/\sqrt n>3/4\). At \(n=32768\), the square has side 174, uses 32,523 names before the 245 extra pins, and has \(4{,}545{,}904{,}342{,}176>2^{42}\) admissible named triples. Thus for every \(n=2^j\) with \(j\ge15\) the lower and upper round to the stated \(3j-2\). At \(j=14\) this square gives 39 versus 40, leaving the integer undecided by this comparison.

More generally the same bounds identify \(\lceil\log_2 D(n)\rceil\) for all except \(O(\sqrt N)\) integer variable counts \(n\le N\). Indeed \(M(n)=n^3/6-O(n^{5/2})\), and a discrepancy between the two ceilings requires a power of two in \([M(n),D(n))\). For a fixed such power \(2^t\), \(n=(6\cdot2^t)^{1/3}+O(2^{t/6})\) by the cubic difference identity. Summing these possible lengths over \(t\le3\log_2 N+O(1)\) gives \(O(\sqrt N)\).

The checker materializes all 23,400 signed permissions on the \(3\times2\) control and evaluates each of the 256 settings of its eight exposed coordinates. Independent SAT enumeration found all 48 complete assignments on that grid and all 648 on the \(4\times3\) control. There were 6,144 full successes across the 256 permission vectors. A fresh SAT solver supplied eight different triples for successive individual deletions. On the \(5\times4\) grid all 3,840 constructed extensions passed and an independent SAT query ruled out every malformed support.

The \(n=32768\) check materializes the 304,218 required clauses and their distinct indices in the \(46{,}908{,}201{,}238{,}528\)-coordinate permission cube. The other coordinates have the implicit value one. Five complete 32,768-bit assignments passed 1,521,090 literal clause checks, with the extra all-negative clause rejecting precisely its named triple. The integer check also covers \(15\le j\le256\). The finite computation uses the sparse representation at that size. It does not instantiate the full upper circuit. The smaller raw cube and the proof give the actual permission projection. The optimum counts inversions alone. The restricted grids admit polynomial-time witness retrieval by scanning available triples and extending one. The unrestricted polynomial-size SAT decision and search questions remain open. [Executable controls](../experiments/check_three_named_cells_in_a_proper_sat_permission_grid.py)
