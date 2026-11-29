# Passing the signed clauses after partial correction of four-row groups

Let \(s=4G>0\) be the number of original signed ternary clauses in a binary four-row lift of a simple tripartite 3-uniform hypergraph. Assume that some assignment makes the number of true literals odd on all rows outside a matching and even on its rows. A deterministic polynomial-time algorithm produces a word with at most \(9s/100\) failed clauses. This beats the original strict cutoff \(3s/32\) by at least \(3s/800\). Both native witness extensions preserve its loss. The algorithm takes the signed input and a fiber pairing, or recovers that pairing by equality of open primal neighborhoods when the pairs are identifiable. It requires neither the tripartition nor any error indices. [Input model and witness extensions](recovering-a-hidden-matching-from-four-row-fibers.md) · [Original strict cutoff](pinning-one-vote-color-on-switched-matching-sources.md)

## Which equations to keep

Each base triple has four received clauses, indexed by the binary labels of its three sites with fixed local label parity. Each pair of rows in a group shares one site. The matching therefore has at most one row in the group. The four parity equations sum to zero on the left, since each of the six sites occurs twice. An odd sum on the right identifies a group with one error. Write \(O\) for the number of odd groups and \(C=G-O\) for the number of clean groups. A fiber has two sites, so it meets at most two odd groups.

First solve all clean parity equations. The promised word belongs to this affine space. Parameterize it by independent binary coordinates \(z\). In an odd group \(e\), let \(r_1(z),\dots,r_4(z)\) be the four discrepancy bits of the current word against the received parity equations. These bits are affine in \(z\) and their sum as integers is one or three. Define the majority bit
\[
 M_e(z)=\bigoplus_{i<j}r_i(z)r_j(z).
\]
It equals one exactly when three rows disagree. For a clean group set \(M_e=0\). Now allow an additional translation \(y_f\) which flips both sites of each selected fiber \(f\). It toggles all four discrepancies of \(e\) by \((By)_e\), where \(B\) is the binary base incidence matrix. An odd group has just one erroneous parity row if \((By)_e=M_e\), and three otherwise.

Process the rows of \(B\) in clean-first order. Keep a maximal independent set in that order and fit its targets \(M_e(z)\) exactly. All clean rows then have zero discrepancy. For an omitted odd row, the discrepancy between its target and the prescribed sum of the retained targets is a polynomial \(q_e(z)\) of degree at most two. At the coordinates of the promise witness all odd groups have a single error before any translation, so **all these polynomials vanish there**. Each therefore equals one on at most \(3/4\) of the clean affine space. To see the bound, pick a nonzero mixed coefficient of \(1+q_e\) and fix all other variables. The four values on the remaining pair have odd sum and at least one is one. A nonzero affine polynomial is one on at least half the space.

There are at most \(C+O/4\) omitted odd equations. In the odd-row submatrix of \(B\), a column of weight two joins its two rows, while a weight-one column forces its incident row coefficient to zero in a left dependency. Every left dependency is constant on the connected components of this graph, and zero on any component with a weight-one column. In a remaining component on \(h\) rows all \(3h\) incidences come in pairs. Thus \(h\) is even, and \(h=2\) would repeat the same triple, excluded by simplicity. Each surviving component consumes at least four rows. Placing the clean rows first can displace at most \(C\) independent odd rows.

## Choosing the word and scoring its clauses

Under uniform \(z\), the expected number \(w\) of wrong odd intercepts is at most \(3(C+O/4)/4\), and \(w\le O\) identically. Fix the coordinates successively to minimize conditional expected \(w\). A quadratic binary sign sum is polynomial-time computable. For a cross term write the exponent as \(xy+xA+yB+D\). Summing over \(x,y\) leaves \(2(-1)^{D+AB}\) on the other variables. The remaining affine sign sum is elementary. This gives an exact integer comparison at every decision. Solve the retained system for \(y\). The resulting word has exactly \(O+2w\) erroneous parity rows.

Translate the word once more by a uniformly chosen vector of \(\ker B\), using the same bit on the two sites in each fiber. The four even whole-shore translations belong to this kernel. Its projection onto any triple is consequently the full even subspace. A parity-correct row always has a true literal. On an erroneous row exactly one of the four equally likely truth patterns fails. A conditional-expectation choice of the kernel coordinates therefore returns a word of ordinary loss
\[
 L\le \frac{O+2w}{4}
 \le \min\!\left(\frac{3O}{4},\frac{3C}{8}+\frac{11O}{32}\right)
 \le \frac{9G}{25}=\frac{9s}{100}.
\]
For the last inequality, the increasing and decreasing bounds as functions of \(O\) at fixed \(G\) intersect at \(O=12G/25\). To implement the second derandomization, expand each row's all-false indicator into eight binary characters of the kernel coordinates. On every prefix the expectation of a character vanishes until all its arguments are fixed. Both branches can be compared using integer arithmetic. The same proof works without a tripartition whenever the projection of \(\ker B\) onto every odd triple has rank two, which binary elimination checks directly. [Executable search](../experiments/partial_intercepts_on_four_lifts.py)

## Literal controls and scope

The four even triples on two fibers per shore have the complete graph on four vertices as their odd-row incidence graph. With one error per group at complementary sites in every shared fiber, its four desired intercepts obey one relation. Relative to the promise witness, XOR the two trial twin differences on each shore to get three bits. Direct evaluation finds that the relation fails precisely when those three bits are not all equal, on 48 of the 64 difference settings. This attains the \(3/4\) discrepancy and \(O/4\) rank-deficiency bounds. The check repeats after 48 independent scramblings.

Joining these blocks through clean triples gives connected inputs with every odd group crossing three components of the clean difference graph. The checker scored 7,096 original rows in 70 inputs and 312,224 clauses in the two native extensions. It found 278 omitted intercepts, 19 wrong intercepts and 33 ordinary failures in total. It also enumerated 12,288 full raw words on three fixtures. The claimed \(9s/100\) guarantee follows from the argument above for every size. These four-row lifts have short incidence cycles. Search on general high-girth matching-error inputs and full conditional sampling on general YES inputs remain open. [Literal checker](../experiments/check_partial_intercepts_on_four_lifts.py)
