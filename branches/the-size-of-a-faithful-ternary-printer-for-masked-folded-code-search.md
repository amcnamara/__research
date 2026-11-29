# The size of a faithful ternary printer for masked folded-code search

Consider the worst-case-complete Yamakawa–Zhandry relation on an arbitrary table. Its name comprises a mask key and \(t\) folded codewords of length \(n\) over an alphabet of size \(A=q^m\). Let
\[
                         K=tnA .
\]
This counts the independent Boolean oracle entries \(H^{(j)}_i(z)\), one for each repetition \(j\), position \(i\), and symbol \(z\). Write \(p=\operatorname{poly}(\lambda)\) for the length of the named input bits, including the key. A *faithful* source is a proper ternary formula on these named bits and any number of private sites. For every table and **every** name, that name extends to a perfect word exactly when the original verifier accepts it. Each of its \(s\) numbered clauses can be printed with at most \(r\ge1\) classical bit queries to the underlying table, with a common range of row indices. All remaining computation may be unrestricted for the lower bounds. [Yamakawa and Zhandry, *JACM* 2024, v3, Sections 4.3 and 6](https://arxiv.org/abs/2204.02063v3)

**Theorem 1.** The optimal worst-case number of proper ternary rows is
\[
                    \Theta\!\left(\frac{K}{\min(r,\log_2 K)}\right).
\]
More precisely, \(sr\ge K\). For every fixed \(\varepsilon>0\) and \(1\le r\le(1-\varepsilon)\log_2 A\), there is a uniform printer with \(s=(1+o(1))K/r\). Its constrained minimum is exactly \(1-V^H(u)\) for every name \(u\), both on the source and on either five-row native printer at either fixed anchor. A valid name alone describes an oracle-free perfect assignment; any name describes an oracle-free assignment losing exactly one row. The representation supports computing individual rows and assignment bits in time polynomial in \(\lambda\) for the budgets used in the construction.

At fixed projection to the named bits, the best guaranteed normalized loss on every invalid name, with perfect lifts for **all** valid names, is at most \(r/K\). The construction attains \((1-o(1))r/K\) on the source in the stated small-\(r\) range. With the original native denominator \(s\) its minimum has the same value. Counting all microscopic rows divides it by 19 or 25. The previous sampling theorem covers compilers retaining just one valid name on each input, and permits a table-reading decoder. Its conclusion uses the classical search lower bound. The exact price here uses the named folded-code geometry. [Sampled-row theorem](reading-sampled-clause-rows-certifies-a-witness-for-a-total-oracle-search.md)

## Every bit must influence the printer

Fix one legitimate key \(k_0\). Choose a base table whose normalization by \(f_{k_0}\) is one on every coordinate. At this table every \(t\)-tuple of codewords is accepted with that key. On a folded Reed–Solomon coordinate, specifying a symbol specifies \(m\) polynomial evaluations at distinct field points. The published degree parameter \(k\) satisfies \(k+1\ge m\), so every symbol occurs at each position by interpolation. For every bit \(e=(j,i,z)\), select a valid name using that bit. Flipping just \(e\) makes that name invalid.

Pick one perfect full word for each such name at the common base table. Let \(p_e\) be the probability that the printer for a uniformly chosen row reads \(e\) there. On a coupled run with only \(e\) flipped, the same word can fail only on rows that read \(e\). Even adaptive address choices satisfy \(\sum_e p_e\le r\). Consequently one invalid name at a one-bit modification has constrained loss fraction at most \(r/K\). Faithfulness forces every \(e\) to be read when all \(s\) rows are printed at the base. This gives \(sr\ge K\). Reading an entire vector at one symbol costs its number of constituent bits in this theorem.

### Independent truth coordinates in the actual code

A separate lower bound survives arbitrary table preprocessing. Take \(n\ge2\), and put
\[
                h=\min\!\left(m,\left\lfloor
                       \frac{k+1-m}{n-1}\right\rfloor\right).
\]
Reserve every symbol whose first \(h\) scalar entries are zero. Throughout the modified table keep the normalized bits of reserved symbols equal to one. All other bits can be specified independently. For each unreserved \(z\) at a targeted coordinate, interpolate a polynomial having exactly the \(m\) values of \(z\) on that entire block and zero on the first \(h\) points of every other folded block. There are at most \(m+(n-1)h\le k+1\) distinct prescriptions. Every nontarget symbol of this codeword is reserved. Use the zero codeword on each other repetition. The original verifier now accepts this particular name exactly when the chosen normalized bit is one. It never consults any other freely varied bit in a way that affects acceptance.

This gives \(2^{(1-q^{-h})K}\) distinct validity predicates on the original named words. In the published family \(k=\lfloor\alpha mn\rfloor\) up to integer rounding, \(5/6<\alpha<1\), and \(n,m,q\) grow. Thus \(h=\alpha m+O(m/n+1)\) and \(q^{-h}=o(1)\). The finite proof only needs \(h\ge1\).

A formula with at most \(s\) ternary rows uses at most \(3s\) private sites. Relabel them in order of first appearance. Arbitrarily long private variable addresses and arbitrary gaps in their numbering disappear under this relabeling, which preserves extendibility at each of the \(p\) named bits. There are at most \((s+1)[2(p+3s)]^{3s}\) resulting ordered formulas. Comparing the two counts gives \(s=\Omega(K/\log_2 K)\), since \(p=\operatorname{poly}(\lambda)\), \(K\) is superpolynomial, and the case \(s>K\) already suffices. This proof prices faithful ternary descriptions even when their builder sees the whole true oracle.

## A proper clause selects a group of table bits

Use a global active bit \(a\). Four proper clauses \((a,\pm d,\pm e)\) enforce \(a=1\), and cost exactly one failure when it is zero. An ordinary polynomial-size Boolean circuit checks the syntax, the mask key and code membership of the original proof. It also computes each required unmasked bit \(E_{ji}=1\mathbin{\oplus} f_k(x_i^{(j)})_i\) at the **selected** symbol. Its gates have perfect ternary encodings by truth-table rows on two inputs and the fresh output. Constants, unary gates and the implication from \(a\) to a successful syntax and code check use private padding. These rows and the values of their gates are independent of \(H\).

Fix an integer group size \(d'\le r\) and put \(g=\lceil A/d'\rceil\). At each \((j,i)\), divide the named binary symbol \(x_i^{(j)}\) by \(d'\) to obtain a group number and a position within that group. Division by a known integer uses a polynomial-size Boolean circuit in the address lengths. Split the group number into two bit strings of near-equal lengths. For each half, compute the complete collection of its equality flags by extending prefixes, starting from the active bit \(a\). Both collections together cost \(O(\sqrt g)\) gates per coordinate. Distinct copied roots can handle empty halves. The flags are zero when \(a=0\).

For each of the \(2^{d'}\) possible group contents \(B\), form one truth wire or signed literal \(Y_B\) saying that \(E_{ji}\) equals the bit of \(B\) at the chosen remainder. These wires are all computed **once per \((j,i)\)** and used across all \(g\) groups. For example compute flags for every possible remainder and take their union over its 1-positions in \(B\). This costs \(O(d'2^{d'}+\operatorname{poly}(\lambda))\) proper rows. For \(d'=1\), the two signed choices of \(E_{ji}\) suffice.

For each group print just one proper triple. Its first two literals are the negated flags for the low and high halves of that group's address. Read the group's \(d'\) oracle bits to select the **third** literal \(Y_B\), padding the final short group by zeros. All three variable sites are distinct, using private copies if required. Across all coordinates the size is at most
\[
 tn\!\left(\left\lceil A/d'\right\rceil+
       O\!\left(\sqrt{\lceil A/d'\rceil}+d'2^{d'}+
                   \operatorname{poly}(\lambda)\right)\right).
\]
For \(r\le(1-\varepsilon)\log_2 A\) take \(d'=r\) to obtain \((1+o(1))K/r\). At arbitrary larger budgets one may use \(d'=\min(r,\max(1,\lfloor(\log_2 A)/2\rfloor))\). Since \(\log_2(tn)=O(\log\lambda)=o(\log_2 A)\), this yields the upper bound in Theorem 1. The latter choice uses at most polynomially many reads in \(\lambda\), including when the allowed budget is much larger.

For indexed access one may allocate a fixed \(O(d')\) gate positions for each truth pattern, a fixed number per prefix, and a polynomial-size division and mask circuit per coordinate. Unused positions may compute redundant gates on fresh outputs. The arithmetic from a pattern's binary address identifies the designated literals and the corresponding shared prefix wires. It takes polynomial time in \(\lambda\), since \(d'=O(\log A)\). A truth-pattern gate at an index has its value by comparing the designated remainder with the explicitly indexed \(d'\)-bit pattern or its prefix. This procedure evaluates the assignment at one site without listing an exponential menu of patterns or any other groups. [Finite chart, gates and signed group rows](../experiments/grouped_literal_lookups_for_folded_codewords.py)

With \(a=1\), a perfect word has the correct code check and the two correct address flags. The selected group clause on each coordinate requires exactly its original verifier bit. A valid name gives a perfect assignment by filling all gates. With \(a=0\), every address flag vanishes, the code assertion is inactive, and every group clause passes. The active-bit padding contributes exactly one failure regardless of the table or of the name. Thus the pointwise constrained minimum is as claimed. In a native packet the optimizing assignment uses path \((0,t_1,t_1\lor t_2,1)\) at source truths \(t_1,t_2,t_3\). The first two group literals are known from the name and the chosen active bit. Only the third variable or its sign uses \(H\). Thus both native extensions, including their private paths and decorations, are addressable without any further table reads. Each faithful source clause uses the ordinary 19 or 25 rows and their pointwise minimum identity. [Five-row identity](sat-loss-at-five-row-private-junctions.md)

The earlier truth-index compiler took \((p+3)2^p\) triples and also had constrained minimum \(1-V^H(u)\). For this folded-code relation the optimal order depends instead on the number of independent table bits. In both constructions an arbitrarily chosen disabled word passes the project's constant-fraction test for large instances. The remaining question for the unrelativized objective concerns computationally presented SAT instances. [Earlier exact compiler and generic oracle](verified-quantum-search-on-a-generic-oracle-with-deterministic-decisions.md)

The [finite checker](../experiments/check_grouped_literal_lookups_for_folded_codewords.py) constructs actual folded field words by interpolation, independently solves small constrained SAT instances over all private bits, tests non-power-of-two group sizes, and scores both full literal native printers. The masked finite code controls use the stated smaller field, linear mask and degree parameters. The asymptotic theorem uses the published folded-code parameters and mask family.
