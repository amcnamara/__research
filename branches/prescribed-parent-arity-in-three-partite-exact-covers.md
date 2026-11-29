# Prescribed parent arity in three-partite exact covers

For every \(r\ge3\) there is a connected three-partite, three-uniform hypergraph of maximum vertex degree three and a supplied bank of \(2r\) perfect matchings covering **every hyperedge**. Repeated exchange among at most \(r-1\) parents always misses an entire class of matchings. Two rounds with at most \(r\) parents suffice for every matching. An exchange may choose any perfect matching contained in the union of its parents, using the input and unlimited computation. At \(r=4\) this separates three and four parents on a growing family of ordinary proper SAT sources. Iterated three-parent exchange on bipartite perfect matchings has universal support closure. [Bipartite theorem and the contrasting three-terminal graph](matching-exchanges-when-every-edge-is-already-supplied.md)

The missing class behind the frozen-bank importance bound has at least half the uniform witness mass. Even through \(\lfloor N/512\rfloor\) informed edits between valid parents or at output, a frozen bank with only \(A\) additional fair raw donors has full calibrated reverse moment \(2^{\Omega(N)}/A\), where \(N\) counts all original bits. On the same source a fresh scoreable guide of full cost \(1+o(1)\) still requires exponentially many expected calls for an exactly uniform report through subthreshold arity.

## The logical line choices

Use Boolean cells \(x_{ij}\) in an \(r\times r\) grid. For each selected permutation \(\sigma\) impose \(\sum_i x_{i,\sigma(i)}=1\). For every \(i,j>0\) take a permutation containing \((0,0),(i,j)\), extend by matching the other rows and columns in order, and include both this permutation and the one exchanging those two images. Subtract the two equations to obtain
\[
       x_{ij}=x_{i0}+x_{0j}-x_{00}.
\]
If both row and column summands vary, the range of this integer matrix has width at least two. Hence a Boolean solution is constant by rows or constant by columns. One transversal equation then makes precisely one complete row or one complete column active. Conversely every such line satisfies every permutation equation. Additional transversals and repetitions preserve this classification.

Mark the last column. For each row \(i\) add \(y_i=1-x_{i,r-1}\) by an exactly-one pair. For each of \(s\ge1\) private pairs \((u^0_{i\ell},u^1_{i\ell})\) impose exactly one of \(y_i,u^0_{i\ell},u^1_{i\ell}\). When the marked cell is selected its row contributes \(B=2^s\) choices, and otherwise it contributes one. Thus there are \(rB\) row witnesses, \(r-1\) single unmarked columns and \(B^r\) marked-column witnesses, for a total
\[
                  M=B^r+rB+r-1 .
\]
Their named indices and uniform random generation require \(O(rs+\log r)\) random bits in expectation, followed by polynomial-time arithmetic and printing.

## A unique bounded-degree triple matching for each witness

Replace each ordered length-\(r\) permutation check by a prefix encoding. Let \(s_j\) record whether the chosen entry is among positions \(1,\ldots,j\), and give it a complement \(t_j\), for \(1\le j<r\). Use exactly-one pairs \((s_j,t_j)\), the two boundary pairs \((x_1,t_1),(s_{r-1},x_r)\) and the internal triples \((s_{j-1},x_j,t_j)\) for \(1<j<r\). These equations force \(s_j=s_{j-1}+x_j\) in integers with the two boundary conditions, yielding a unique extension. The resulting positive exactly-one system has only groups of size two and three.

The next construction works on any such positive system. For each occurrence \(v\) of a logical variable, create vertices \(A_v,B_v\) in the first two parts. Write \(v^+\) for the next occurrence of that same variable in cyclic order. For a check of width \(q\) put one vertex \(C\) and \(q-1\) vertices \(D_1,\ldots,D_{q-1}\) in the third part. At its occurrence \(v\) in position \(j\), include the true triple \((A_v,B_v,C)\). Include the false triple \((A_{v^+},B_v,D_{j-1})\) when \(j>1\), and \((A_{v^+},B_v,D_j)\) when \(j<q\). All triples are distinct. Each \(A\) and \(B\) has degree at most three, \(C\) has degree \(q\), and each \(D\) has degree two.

Each \(B_v\) selects one triple. Covering every \(A_v\) forces the true/false choices to be constant around that variable's occurrence cycle. Covering \(C\) then enforces exactly one true occurrence in its check. Given the true position \(a\), every \(j<a\) must use \(D_j\), by induction from the left end, and every \(j>a\) uses \(D_{j-1}\), by induction from the right. Thus each logical assignment gives exactly one perfect matching. All its selected triples at any occurrence are determined by the active position of its own small check.

Connectivity follows already on the logical grid. The first permutation in a pair joins \(x_{00}\) to \(x_{ij}\), and its unchanged \(r-2\) interior cells connect it to the exchanged permutation containing \(x_{0j}\) and \(x_{i0}\). The prefix checks connect all positions of a transversal. Occurrence cycles connect the copies of each logical bit, and each \(C\) connects its true options. The filler vertices and mark checks all attach to this connected incidence graph.

Finally use one Boolean bit for each hyperedge and exactly-one constraints for all three parts. At each vertex force a private triple to zero with seven proper clauses. Pad at-least-one rows and pairwise exclusions with these zeros to width three. Each matching still has one raw extension. If \(T\) is the number of ordered grid checks, then each part of the hypergraph has
\[
 I=(5r-4)T+r(2+3s)
\]
vertices, and it has \(E=(11r-10)T+r(4+7s)\) hyperedges. Indeed a small group of width \(q\) contributes \(q\) occurrences and \(3q-2\) triples. There are \((2r-1)T+r(s+1)\) small groups. The proper source has \(N=E+9I=(56r-46)T+r(22+34s)\) bits and bounded occurrence. [Complete printer, legal generation and guide](../experiments/bounded_parent_exchanges_on_three_partite_covers.py)

## The exact exchange arity

Supply two fine matchings for each row. Their marked cell takes respectively the first or second alternative in every private pair. These \(2r\) matchings cover every printed hyperedge. In each transversal every possible selected position occurs in some supplied row. The prefix pairs can therefore realize either position, and an internal prefix triple realizes all three positions by choosing before, at or after its cell. At a mark triple the two matching variants of that row and a different row realize all three positions. In a small check, a true triple occurs when its slot is selected, and each available false triple occurs by selecting a position on its corresponding side.

Every fine row witness is supported by its two supplied variants because the choices at different mark pairs are independent. To construct any fine column, select one fine parent on every row. On a marked target column use the target's entire mark pattern at the corresponding row. On an unmarked column any row variants suffice. At a given original permutation check a unique row has its chosen cell at the same position as the target column. This parent supplies the target's entire local matching in every small check derived from it. A mark check on an unmarked target can use any parent from a different row, and a mark check on the marked target uses its corresponding row parent. Their union thus supports the target. Constructing the needed row witnesses and then selecting the column takes at most two rounds.

A first witness of any column type needs a true triple for each of its \(r\) primary cells. No other column selects any such cell, and a row parent can cover only one of them. Each cell occurs in the printed grid, so even a single true triple at a nominated occurrence certifies this requirement. Consequently arity below \(r\) cannot create a previously absent column type, even if all other types are available with every fine variant. From the supplied bank and arity \(2\le a<r\) the full closure is exactly the \(rB\) row witnesses. Repeated use, adaptive selection and exact point scores preserve the invariant.

## Distance on the named proper source

For the edit bound first add all cyclic shifts of the output column labels to the selected permutations and remove duplicates. In the resulting collection \(\sigma^{-1}(j)\) is uniform over rows for every fixed column \(j\), since each cyclic-shift orbit contributes every row once. Give every permutation the following orders, each with \(s\) independent copies of its prefix variables. Name rows by the first \(r\) binary strings of length \(\lceil\log_2 r\rceil\). For each binary mask list its zero-inner-product rows followed by its one-inner-product rows. Include the order increasing within each group and the order decreasing within each group. This is a polynomial-size explicit print with \(T\ge s\).

For any two distinct rows, half the masks put them in different groups. On each such mask their position distances in the two orders sum to \(r\). The average over all orders is therefore at least \(r/4\). Comparing a column to another column, the selected grid positions belong to different rows in every permutation. Comparing a column to a particular row, they differ in a fraction \(1-1/r\) of permutations. When the positions differ by \(d\), exactly \(d\) prefix indicators change. Each changed indicator's private complement group changes its selected true triple, costing at least two distinct named edge bits. Thus the distance from any column to every other coarse type is at least
\[
                  \tfrac12 T(r-1)\ \ge\ N/336 ,
\]
where \(N\le112rT\) and \(r\ge3\). Zero-pad names and all local routing choices are included. Induction now allows, in addition to exchanges, arbitrarily many changes of at most \(\lfloor N/512\rfloor\) named bits between valid parents and one such informed final edit. These operations still cannot produce an absent column type.

## Uniform witnesses and full physical prices

Designate the unique first unmarked column \(w_*\), with uniform mass \(p=1/M\). Give it independent guide mass \(e=rs/M^2\), distributing the rest uniformly over the other \(M-1\) matchings. The guide un-ranks integer indices and scores any raw word exactly. Direct summation gives
\[
    C(U,\mu)-1=\frac{(p-e)^2}{e(1-e)}<\frac1{rs}.
\]
For arity \(a<r\), the stated edits and any free bank lacking \(w_*\), a uniform report requires a guide arrival of \(w_*\) with probability at least \(p\). Summing arrival indicators at a stopping time gives the lower bound \(p/e=M/(rs)\) expected draws. Accept every \(w_*\) and accept every other guide word with probability \(e(M-1)/(1-e)\). This attains equality. It applies even if every other matching is a usable free parent. At arity \(r\) the supplied \(2r\) parents and the constructive uniform sampler need zero guide draws. At fixed \(r=4\), \(N=\Theta(s)\) and the restricted price is exponential in \(N\).

Use the calibrated balanced physical compiler with \(m\) program rows, \(q=6m+2\) orientation bits, common maximizing multiplicity \(F\) per raw witness, log-oscillation at most \(\eta=o(1)\), and off-maximum weight at most \(\delta=e^{-16m}\) times the least maximizing weight. Write \(\zeta=\delta/(MF)\). Completing a fresh scored guide word uniformly in its maximizing fiber, mixing a fair orientation with probability \(\nu=2^{-m}\) and taking the actual microscopic conditional gives full reverse moment at most \(e^{2\eta}C(U,\mu)/(1-\nu)+2^q\delta^2/\nu=1+o(1)\) when \(rs\to\infty\). An independent uniform witness generator gives an exact expected-polynomial full sampler at each fixed retained degree. [Calibrated completion with both selector phases](completing-uniform-witnesses-on-the-balanced-physical-template.md)

Now freeze the row bank, use \(a<r\) and permit at most \(A\) independent fair raw donors. A donor used in an exchange must first yield a valid parent within its edit budget. A fair donor used directly for output may be edited by the same amount. Until some column first appears, every valid descendant is a row. A fair word is within \(N/512\) of any column with probability at most
\[
   (B^r+r-1)\,2^{-N}\sum_{j\le N/512}\binom Nj\ \le\ 2^{-3N/4}.
\]
Here \(H_2(1/512)<1/8\), \(B^r+r-1\le 2^{rs+1}\le2^{N/8}\). The target event of reporting a column has physical mass at least \(B^r/[M(e^\eta+\zeta)]\ge 1/[2(e^\eta+\zeta)]\). By the union bound and Cauchy–Schwarz on that event the full moment is at least \(2^{3N/4}/[4A(e^\eta+\zeta)^2]\). This argument allows dependent subsequent parent choices and arbitrary remaining physical completion. For a bank containing all other columns but missing \(w_*\), the fair eligibility for that one word is at most \(2^{-7N/8}<e\). An exact physical output then needs \((1-o(1))M/(rs)\) expected guide or fair trials, and thinning plus the exact physical correction takes \(O(M/(rs))\). [Physical event and stopping-cost transfer](rare-witnesses-in-exact-balanced-physical-draws.md)

## Reproduction

Direct enumeration over 66,048 logical matrices gave exactly the stated lines. An independent Algorithm X search on the triples found all 16 and 27 fine matchings of the compact three- and four-row sources at \(s=1\). The checker constructed all 364 matchings of four fixtures, exhausted eight subthreshold exchange closures and 151,700 pools drawn from every matching except one selected column. It evaluated 2,911,206 proper source rows. The spread four-row layout has 34,400 named bits. Across 254 column-to-other comparisons its minimum distance was 2,576. The ordering check tested 4,959 named row pairs. The checker also evaluated 16,512 indexed balanced rows and sixteen complete draws on a separate one-parity microscopic fixture. It evaluates the registered bound at the actual compiler size of the smallest source. [Independent checker](../experiments/check_bounded_parent_exchanges_on_three_partite_covers.py)

    python3 -B experiments/check_bounded_parent_exchanges_on_three_partite_covers.py
