# What an odd-clause parity basis returns on a satisfiable source

For each fixed incidence girth bound \(g\), there is a growing family of connected, proper, linear satisfiable 3-CNFs on which the random greedy odd-row basis outputs a word below \(3S/32\) failed source clauses with probability \(\exp(-\Omega_g(S))\). Here \(S\) counts the original signed clauses. The same bound holds when the chooser sees the entire signing and takes *any* basis, then samples its affine solution uniformly. Both constant words satisfy every clause of the examples. For either five-row printing, even an exact conditional completion of the proposed source word has exponential full second moment. This resolves the global row-basis test on the high-girth source decision family. [Source decision](high-girth-source-junctions-at-nine-bits.md) · [Native tables and verifier](sat-loss-at-five-row-private-junctions.md)

## Four translations inside each source cell

Write \(A\) for the binary matrix whose row has a one on each variable of a clause. If \(f_C\in\{0,1\}^3\) is its unique false assignment, its odd-literal equation is \((Ax)_C=b_C=1\oplus (|f_C|\bmod 2)\). The tested algorithm shuffles the rows, retains each row that increases binary rank, then draws a uniform solution to the retained equations. When all the odd equations are consistent, every basis forces all of them and every draw passes perfectly.

Take a three-partite cell with \(m\) clauses on distinct triples and a right side \(b\) such that every word misses at least \(7m/16\) parity equations. Choose any false corner of weight one when \(b_C=0\), and any of weight two when \(b_C=1\). This realizes the specified right side and preserves the all-zero and all-one witnesses. Given any word, flip either zero or two whole parts. The four choices act on each triple by all four even translations and preserve its parity. If the odd equation is met, all four assignments satisfy the clause. If it is missed, exactly one translation gives its false corner. Thus the **sum** of the four ordinary losses equals the number of missed parity equations. The ordinary loss of a uniform translate has mean at least \(7m/64\) for *every* starting word.

Use \(k\) disjoint copies of the cell, with a designated site in each. Between consecutive designated sites \(u,v\) add the clause \((\neg u,v,z)\) with a fresh private \(z\) for that bridge. It preserves both constant witnesses. It joins two components by a tree in the incidence graph, preserves linearity and adds at most two occurrences to an old variable. There are \(S=km+k-1\) clauses. The four translations in each cell still act independently on the complete formula while preserving every row parity. For each bridge, flip its private bit by the XOR of the two endpoint changes. Hence the direct product of the cell actions lies in the kernel of the **full** unsigned row matrix.

A uniform solution to any consistent subset of row equations is uniform on orbits of this product. This remains true if the subset, its right sides, or a mixing distribution over cosets depend on the full signed source. Conditional on one orbit, the internal losses of the cells are independent, lie in \([0,m]\), and each has expectation at least \(7m/64\). Bridge losses are nonnegative. For \(m\ge12\), Hoeffding's bound gives
\[
   Q\{V<3S/32\}
   \le \exp\!\left[-2k\left(\frac{m-6}{64m}\right)^2\right]
   \le e^{-k/8192}.
\]
In particular the bound holds for *every* row order on the same signed family. The uniform greedy algorithm, a basis chosen by full parity optimization, and arbitrary proposals constant on fibers of the complete parity map all obey it. Conditional retries multiply the bound by at most the number of trials when each trial has the stated law given its history.

## A bounded-degree cell at every prescribed girth

Fix \(D=768\) and \(r=\max(1,\lfloor g/2\rfloor-1)\). Start with three parts of \(n\) isolated sites. Add one unsaturated site from each part whenever they are pairwise at distance greater than \(r\) in the current *primal* graph, where two variables are adjacent when they share a clause. Stop sites at degree \(D\) in the hypergraph. Each added row is proper and shares at most one site with any old row. A new incidence cycle through it would contain an old primal path between two of its sites. Its length is at least \(2(r+2)>g\).

A primal ball of radius \(r\) contains at most \(B=(1+2D)^r\) sites. When every part has more than \(2B\) unsaturated names, take any first site, a second outside its ball, then a third outside both balls. At termination some part therefore has at most \(2B\) unsaturated names. Take \(n\ge4B\). Counting degrees in that part gives at least \(D(n-2B)\) clauses on at most \(3n\) used sites. Some connected component has \(q/m\le6/D=1/128\), since the ratio on their union is a clause-weighted average. It has \(m\ge384\).

For independent fair right sides, the number of mismatches for any one word is binomial \((m,1/2)\). The probability some word has fewer than \(7m/16\) mismatches is at most \(2^q e^{-m/128}<1\). One deterministic construction fixes successive right-side bits to minimize the conditional number of close words, summed over the remaining sign choices. The conditional expectation of the count starts below one and ends at zero. It can be computed by binomial sums over the cell's finite parity image. At fixed \(g\) this construction costs a constant independent of \(k\). The growing family is deterministic and uniformly printable in polynomial time for each fixed \(g\). Its source occurrence bound is \(770\).

One may also let the girth grow. With \(n=4B\), the selected cell has \(m\le Dn=O((1+2D)^r)\). Choosing increasing \(g\) and \(k=2^{3n}\) makes the cell enumeration polynomial in the final output size. In this choice \(m=O(\log S)\), the incidence girth exceeds \(\Omega(\log\log S)\), and the success bound is \(\exp[-\Omega(S/\log S)]\). The fixed-girth family gives the stronger exponent linear in \(S\).

## A signed Latin square with a short distance certificate

There is a second explicit cell requiring no search for its signs. Set \(d=2^h\), \(G=\mathbb F_2^h\times\mathbb F_2^h\). For every \(a=(p,q),b=(r,s)\in G\) print one row on sites \((A_a,B_b,C_{a+b})\), with odd right side \(q\cdot r\). Any pair of names from different parts determines the third, so the cell is linear. It is connected since every \(A,B\) pair occurs and every \(C\) occurs. Set the false corner by the preceding weight rule. To bound its parity agreement, define the real \(d\)-dimensional signed permutation matrices
\[
 U_{p,q}|v\rangle=(-1)^{q\cdot v}|v+p\rangle .
\]
They satisfy \(U_aU_b=(-1)^{q\cdot r}U_{a+b}\) and \(\operatorname{tr}(U_a U_c^T)=d\,\mathbf1\{a=c\}\), by the translation and the sum of a binary character. For any sign vectors \(A,B,C\) on the parts put \(M_A=\sum_a A_aU_a\), and likewise for \(B,C\). Each Frobenius norm is \(d^{3/2}\). The unnormalized correlation of the assignment with the desired right side is \(d^{-1}\operatorname{tr}(M_A M_B M_C^T)\). Cauchy–Schwarz and \(\|M_A M_B\|_F\le\|M_A\|_F\|M_B\|_F\) bound its absolute value by \(d^{7/2}\). Dividing by the \(m=d^4\) rows gives bias at most \(1/\sqrt d\). At \(h=5\), every word misses more than \(2m/5\) odd equations. The four translations then have mean ordinary loss above \(m/10\), enough for the same exponential conclusion with positive per-cell margin \(m/160-3/32\). At \(h=6\) the \(7m/16\) guarantee holds directly.

## Native second moment, further pins and reporting edits

At \(t=2^{-256}\) each five-row printer gives its projected cold law \(P\) mass at least \(1-2^{-18S}\) on \(E=\{V<3S/32\}\) on every perfect source. This follows by summing the actual helper table over the offending words and using either constant witness in the denominator. For any completion of the proposed junctions to all named bits, Cauchy–Schwarz gives
\[
  \sum_z P_{\rm full}(z)^2/Q_{\rm full}(z)
   \ \ge\ P(E)^2/Q(E)\ \ge\ (1-2^{-18S})^2 e^{k/8192}
\]
on the high-girth cells. The value is infinite if some positive target atom is absent. Reading either constant source witness gives an actual zero-loss native lift by choosing a true edge in each signed clause. On the fixed-cell chain one can also contract the exact positive source factors by enumerating a cell conditional on its single designated bit and passing a two-entry message along the chain. Sampling these bits backwards, then the cell interiors and the private native blocks conditionally, gives full moment one. [Original finite-temperature contraction](sat-loss-at-five-row-private-junctions.md)

There is quantitative slack for sign-dependent work on the source variables. Imposing at most \(u\) extra consistent binary affine equations on a uniform row fiber increases the likelihood ratio by at most \(2^u\), including choices made after viewing the entire signed input and before drawing from the new fiber. Editing at most \(k m/[256(D+2)]\) source bits after viewing the draw can reduce its ordinary loss by at most \(km/256\). Subtracting this from the earlier mean margin leaves at least \(km/256\). The edited passing probability is bounded by \(2^u e^{-k/32768}\) per trial, which stays exponentially small when \(u\le k/65536\). A procedure that determines the orientations using the full clauses before reporting can instead output a perfect word.

The checker enumerates all 384 order/syndrome combinations on four linear triples and all 3,072 solution atoms, checks 32 global bridge interleavings against the exact product distributions, and lifts both constant witnesses to both literal native printers. It also checks finite girths, conditional sign selection, 33,824 signed matrix actions and all 1,048,576 printed clauses of the \(h=5\) Latin square. [Source constructions](../experiments/odd_bases_on_signed_source_clauses.py) · [Exact tests](../experiments/check_odd_bases_on_signed_source_clauses.py)

    python3 -B experiments/check_odd_bases_on_signed_source_clauses.py
