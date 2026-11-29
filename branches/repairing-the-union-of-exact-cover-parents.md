# Repairing the union of exact-cover parents

On a 34,400-bit proper source, three parents need exactly **138 new triples** to produce their first column witness. They need **142** to reach every witness. With two parents the corresponding thresholds are **396** and **404**. The child may delete any number of triples and insert up to the stated cap outside the entire parent union, even when the starting union is far from a matching. Each retained child must be a perfect matching. A separate result below permits arbitrary independent fair bit masks to serve as parents directly. [Named hypergraph, row bank and unmodified exchanges](prescribed-parent-arity-in-three-partite-exact-covers.md)

## Counting the missing triples

Use the spread three-partite source on \(r\) rows, \(s\) private binary choices per marked cell and \(T\) ordered transversal checks. Its \(2r\) supplied row parents cover every actual hyperedge. For a target matching \(w\) and parent pool \(D\), its insertion cost is \(|w\setminus\bigcup D|\), counting actual hyperedges. All forced-zero auxiliary bits have their determined values.

In a single positive exactly-one check of width \(q\), let \(x\) be the target's chosen position and \(P\) the nonempty set of positions chosen by the parents. The true triple is missing exactly when \(x\notin P\). At an inactive position \(j<x\), the target uses the right filler. It is unsupported exactly when all parents choose positions at most \(j\). At \(j>x\) the corresponding condition for the left filler is that all parents choose positions at least \(j\). Thus the local insertion count is
\[
               \mathbf1_{x\notin P}+\operatorname{dist}(x,[\min P,\max P]).
\]
Across all prefix and recurrence groups of one ordered *grid* check the count becomes
\[
        L(x,P)=\mathbf1_{x\notin P}+5\operatorname{dist}(x,[\min P,\max P]).       \tag{1}
\]
If the target lies between two observed positions, every prefix value it needs is available. The only missing triple for an unobserved interior target is the true triple of its chosen primary occurrence. If \(x\) lies \(d>0\) positions outside the observed interval, \(d\) private complement groups each lose two triples. The two recurrence groups at the target and the nearest observed position each lose two triples. Each of the \(d-1\) intervening recurrences loses three. The total is \(2d+4+3(d-1)=1+5d\). At the ends, the two-position boundary recurrences give the same cost. Different groups have different occurrence vertices, so these counts add exactly. This accounts for the private routing of the actual hypergraph. Sparse logical transversals and a compiler preserving the count of failed permutation checks have separate guarantees. [Sparse logical checks and their literal loss](sparse-transversal-checks-for-row-and-column-exchange.md)

## First-column and full-closure thresholds

Let \(2\le a<r\). For a target column \(c\) and a set \(D\) of donor row or column types, sum (1) over the \(T\) checks to obtain \(G(c,D)\). At each check the grid position of each type consists of the unique cell where that line intersects the transversal. Repeated parents of one type produce one grid position. Let
\[
 J_1=\min_{\substack{D\ {\rm rows}\\|D|=a}}G(c,D).
\]
For row donors this value is independent of \(c\). At each fixed row ordering, the target position is uniform across the cyclic column shifts, whereas the donor positions are fixed. Any unmarked target can use the minimizing row parents. Its mark groups require inactivity at each row, which is supplied by some other donor row since \(a\ge2\). A first marked target from rows needs at least as many grid insertions. Thus \(J_1\) is precisely the threshold for the first column, and every unmarked column becomes available there.

Let \(c_*\) be the marked column and let \(D\) now range over distinct row types and previously available unmarked columns. Write \(R(D)\) for its rows. Put
\[
 J_{\rm mark}
  =\min_{|D|=a}\left[G(c_*,D)+(r-|R(D)|)(2+2s)\right],
 \qquad J_{\rm all}=\max(J_1,J_{\rm mark}).
\]
Before the first marked column, a row without its own row parent has only inactive marked-cell choices in every parent. The target must change the two-position activation group at cost two. Each private pair belongs to a three-position group whose inactive option is first. Activating the middle or the last option costs respectively two or three insertions. The all-middle choice minimizes them all at \(2s\) per uncovered row. At a covered row its supplied all-middle parent already realizes the mark groups. Thus the displayed minimum is a lower bound on *every* first marked target and is attained by the all-middle target once the unmarked donors are available. Duplicate parent types cannot improve this lower bound, and a donor pool can be extended to size \(a\).

After opening the marked column, import the desired \(s\)-bit pattern on one row at a time with zero insertions. Use the current marked-column parent for all grid checks and all other rows, and a donor of the selected row for its own mark groups. The desired row donor is itself a zero-insertion child of the two supplied row variants. These constructions prove the exact full-closure threshold \(J_{\rm all}\) and give an exact uniform generator by unranking a target and constructing its legal history. The finite optimizer enumerates coarse donor sets and checks the resulting physical insertion count. [Optimization and executable assembly](../experiments/pooled_insertions_on_three_partite_covers.py)

There is a closed form over a growing range of arities. Take \(r=2^m\ge16\). In every Walsh row order the two endpoints lie among
\[
      E_0=\{0,r-1\}\cup\{2^j,r-1-2^j:0\le j<m\}.
\]
For a nonzero mask, its least set bit \(j\) gives the smallest row with odd inner product. Flipping that bit in \(r-1\) gives the largest row in the opposite parity class from \(r-1\). Together with zero and \(r-1\), these are the extrema of the two ordered groups. Reversing within both groups preserves the list. The zero mask uses the two ordinary endpoints. If \(|E_0|\le a<r\), choose donor rows including \(E_0\). Every target position is then between the donor extrema, leaving one missing primary triple exactly on checks where the target row was omitted. On any other pool prior to the first target column, only actual row parents can supply those primary triples. Each contributes at most \(T/r\) of them, even when every other column is free. Hence
\[
          J_1=(r-a)T/r,\qquad J_{\rm all}=(r-a)(T/r+2+2s).
\]
For the unique unmarked target with every other witness freely supplied, the first of these is also the exact threshold for that specific missing witness. On the smaller four-row spread print the optimizer and direct whole-matching closure yield the thresholds stated above. Supplying every other matching also leaves the designated unmarked column's threshold at 138 for three parents and 396 for two.

## Independent fair masks used directly as parents

Allow a stored independent raw fair bit string to contribute **all** of its selected hyperedges to any parent pool, even when it violates many vertex constraints. The sampler can retain all such donors and use their displayed contents to select a pool. Synthesized children going back into the bank must be perfect matchings. If arbitrary invalid unions of earlier pools could themselves be retained, repeatedly unioning the initial edge-covering bank would already supply the entire graph.

Fix a previously absent column type, and consider a first creation with \(d\ge1\) fair masks and at most \(a-d\) other parents. For each of the \(T\) grid checks its chosen primary variable has a required true hyperedge. These \(T\) triples are distinct and independent of all \(s\)-bit variants. A valid row parent supplies precisely \(T/r\) of them. A different column supplies none. Fixing a set of \(a-d\) row indices that includes the ones used leaves
\[
                n_d=(r-a+d)T/r
\]
specified triples. Among \(d\) fixed fair masks their uncovered count is exactly \({\rm Bin}(n_d,2^{-d})\). If at most \(A\) fair donors are available and the insertion budget is \(j<(r-a)T/r\), the arrival probability of one designated column type is bounded by
\[
     \sum_{d=1}^{\min(a,A)}\binom Ad\binom r{a-d}
         \Pr\big[{\rm Bin}(n_d,2^{-d})\le j\big].                         \tag{2}
\]
For any first column from rows, multiply by \(r\). This bound holds under adaptive reuse, choice of informed additions and arbitrarily many valid intermediate exchanges. Expose all \(A\) independent donor masks in advance and union over their potential indices and all row sets. Success of a final report on the same named event also forces coverage of the designated true triples.

Since \(r>a\), the means \(n_d/2^d\) decrease to \(T/2^a\). At \(j\le T/2^{a+1}\), a binomial lower-tail bound makes each summand's probability at most \(\exp[-T/(8\cdot2^a)]\). For fixed \(r,a\), polynomial \(A\) and growing \(s\), first-column probability is exponentially small in \(N\). The calibrated physical target gives columns probability at least \(1/[2(e^\eta+\zeta)]\), in the notation of the parent proof. Cauchy–Schwarz therefore gives exponential full reverse moment even with these *invalid* fair parents.

For an expected-cost control take \(r=4,a=3\), print each set of grid checks \(16s\) times, so \(T=3072s\), and allow \(j\le T/16\) insertions. Give the unique first unmarked column guide mass \(e=4s/M^2\) and target mass \(p=1/M\). All other matchings may be free at startup. At a random stop let \(V\) count the total guide and fair draws. Up to the hard truncation \(A_0=\lceil s/e\rceil\), (2) is at most \(192A_0^3\,2^{-48s}=o(p)\), using \(M\le2^{4s+1}\). Beyond this truncation use \(\Pr(V>A_0)\le\mathbb EV/A_0\). Actual guide arrivals have probability at most \(e\mathbb EV\). Thus \(p\le(e+1/A_0)\mathbb EV+o(p)\) for an exactly uniform witness, giving \((1-o(1))M/(4s)\) expected total draws. Exact thinning costs \(M/(4s)\). Replacing \(p\) on the left by \(p/(e^\eta+\zeta)\) preserves the asymptotic lower bound for an exact full physical output under the same raw reporting operations. The registered completion after thinning attains \(O(M/(4s))\). [Full weights and exact correction](prescribed-parent-arity-in-three-partite-exact-covers.md)

## A logarithmic threshold for fair-parent arity

Let \(r=\max(4,\lceil(\log_2(s+2))^2\rceil)\) and use the original spread layout. Then \(s\le T\le O(sr^4)\), and a perfect matching contains \(I=(5r-4)T+r(2+3s)\) hyperedges. In particular \(\log I/\log T\to1\). With \(a\le(1-\epsilon)\log_2 T\) and polynomial \(A\) in the printed size, the logarithm of the prefactor in (2), including all \(r\) target types, is \(O(a\log(A+r))=O(\log^2 T)\). The binomial exponent has order at least \(T^\epsilon\), already through \(j\le T/2^{a+1}\) additions. The full moment therefore grows faster than every polynomial.

At \(a\ge\lceil\log_2(2I)\rceil\), sample a target uniformly by unranking. A fresh pool of \(a\) fair masks covers its entire matching with probability \((1-2^{-a})^I\ge1/2\). Retry with independent pools until success and report the named target with its unique auxiliary values. This uses at most \(2a\) fair draws in expectation, zero guide draws and zero insertions. It gives an exact uniform witness on every input in the family and hence an exact expected-polynomial full sampler on the balanced print. Together the two bounds give a sharp leading constant one for the ratio \(a/\log_2 T\) with direct fair-mask parents. In this regime valid-parent exchange alone still requires \(r\) parents to create a first column without insertions.

The checker exhausts 8,142 literal prefix deficits and 13,382 whole-union tests, and constructs 345 named targets at their full thresholds. It verifies 4,064 Walsh endpoint orders, 38,874 independent fair-mask histories and 13,104 adaptive pool choices. On three physical matching graphs it generated 96 exactly uniform witnesses by fresh fair-parent pools. The first-hit, arbitrary-mask and exact full-output statements each use the specified raw donor and completion rules. [Reproducer](../experiments/check_pooled_insertions_on_three_partite_covers.py)

    python3 -B experiments/check_pooled_insertions_on_three_partite_covers.py
