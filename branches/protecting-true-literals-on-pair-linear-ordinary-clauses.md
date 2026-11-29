# Protecting true literals gives a passing word at seven occurrences

Let a proper ordinary three-literal formula have \(s\) rows. Call the supports pair-linear when any two rows share at most one variable. For **every signing** of such a formula, if each used variable occurs at most seven times, a deterministic polynomial-time algorithm returns a word losing strictly fewer than \(3s/32\) rows. This holds at arbitrary density and incidence girth. On both original five-row prints one can recover the source from the complete shuffled, renamed and site-switched input and return a physical word with the same loss. In particular there is no far-NO signing at this cutoff in the class.

A simpler randomized algorithm starts with independent fair bits and independent site priorities. In each satisfied clause, hold the true site of highest priority. Flip every site held by zero clauses. Every initially satisfied clause keeps a true literal. With continuous priorities the expected old loss satisfies
\[
       \mathbb E V\ \le\ \frac{1173771}{12544000}s
       =\left(\frac3{32}-\frac{2229}{12544000}\right)s .
\]
The full signed input matters. At seven occurrences a polynomial menu of words chosen using only the relative signs within each clause can have exponentially small passing probability on a connected planted family. The preceding full-sign construction allowed arbitrary degrees at logarithmic positive density excess. Håstad's published bounded-occurrence CSP theorem gives a nontrivial approximation for a broad class of predicates. The present calculation certifies the specified strict verifier on every pair-linear signing through degree seven and gives a sharp degree boundary for this single update. [Pair-data obstruction](a-signed-cut-or-an-exact-clause-forest-at-the-ordinary-cutoff.md) · [Sparse full-sign constructor](cubic-loss-on-unbounded-signed-cut-cliques.md) · [Håstad, *Information Processing Letters* 74 (2000)](https://www.csc.kth.se/tcs/projects/publications/cspbounded.pdf)

## Protection of a false row

Condition on all three literals of a row \(C\) being false, an event of probability \(1/8\). Its site \(i\) can be held only by the \(k_i\) other rows in which its literal has the opposite sign. Those rows have disjoint pairs of other sites and none of these sites is in \(C\), by pair-linearity. Write \(E_i\) for the event that \(i\) is free to flip. Given its priority \(u\), each other site is both true in its row and higher in priority with probability \((1-u)/2\). Hence
\[
              q_k=\Pr(E_i\mid C\text{ false})
              =\int_0^1[1-((1+u)/2)^2]^k\,du .
\]
The false row is repaired exactly on \(\bigcup_{i\in C}E_i\).

Two such tests can share outside sites. At a shared site whose two literal signs disagree, opportunities to outrank the two roots are mutually exclusive. Given root priorities and all other outside variables, the two free-event indicators are increasing functions of their respective opportunities. Replacing the shared site by independent copies therefore increases or preserves their joint expectation. Do this successively at every site with disagreeing signs. At a site with agreeing signs keep the common bit and priority. Let \(h\) count these agreeing shared sites for this pair of roots.

Use one bipartite vertex for each of the \(k\) and \(l\) tested rows on the two sides. Each retained shared site joins its two rows. The resulting bipartite graph is simple and has maximum degree two. A row on either side has two competitors, and two distinct source rows cannot share two sites. Missing competitors in the graph are private. Write \(J(k,l,h)\) for the maximum joint free probability over all these graphs with \(h\) edges and with aligned shared signs. This gives a universal upper bound for the original pair on the false row.

Here is the finite arithmetic defining \(J\). Given two root priorities use \(x=(1+u)/2,\ y=(1+v)/2\), independently uniform on \([1/2,1]\). Each competitor can be represented by a uniform rank on \([0,1]\) which beats its root when it exceeds the corresponding threshold. On \(x\le y\), select \(a\) left and \(b\) right rows in inclusion-exclusion for the event that every row supplies a beating competitor. If \(t\) overlap edges lie between the selected rows, the corresponding intersection has probability \(x^{2a}y^{2b-t}\). On the other root order the powers are \(y^{2b}x^{2a-t}\). Integrate and multiply by \((-1)^{a+b}\). Each connected overlap graph is an alternating path, an even cycle of length at least four, or an isolated vertex. Multiplying their subset-count polynomials enumerates every case. For \(0\le k,l\le6\) there are 1,107 part-preserving isomorphism types and 230 attainable triples \((k,l,h)\).

## Summing the signed triangle charges

Use the following rational coefficients. Entries indexed above six are zero in all three rows. The weights \(t_k\) only enter the proof. The actual update tries to repair a row using every free site.

| Opposite occurrences \(k\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| \(t_k\) | \(1/5\) | \(12/25\) | \(48/53\) | 1 | 1 | 1 | 1 |
| \(10000 A_k\) | 0 | 119 | 106 | 19 | 16 | 7 | 3 |
| \(10000 B_k\) | 400 | 400 | 400 | 258 | 64 | 26 | 11 |

The finite certificate is
\[
      2t_k t_lJ(k,l,h)\ \le\ B_k+B_l+h(A_k+A_l).                       \tag{1}
\]
The first evaluator enumerates all products of the path and cycle polynomials above and tests all 230 inequalities with rational arithmetic. The independent evaluator starts with isolated right vertices and appends one left vertex with zero, one, or two neighbors of available degree. After each addition it identifies isomorphic components by left size, right size and edge count. It independently prices a graph by selecting only left rows. Conditional on these rows failing at the smaller threshold \(x\), a right row with two selected endpoints has no chance to beat \(y\), one selected endpoint gives \(1-y\), and zero gives \(1-y^2\). Integrating these products in both threshold orders reproduces every one of the 230 maxima. When either index exceeds six the corresponding thinned event has weight zero and the nonnegative right side charges suffice. [First exact enumeration](../experiments/protected_true_literals_on_pair_linear_clauses.py) · [Independent enumeration and literal tests](../experiments/check_protected_true_literals_on_pair_linear_clauses.py)

For root \(i\) use \(z_i=t_{k_i}{\bf1}_{E_i}\). Pointwise, the conditional probability of at least one independently thinned repair is \(1-\prod_i(1-z_i)\), which is at least \(\sum_i z_i-\sum_{i<j}z_i z_j\). It is bounded above by the indicator of an actual repair. Apply (1) to the pair terms. The base costs give one \(B_{k_i}\) per incidence.

For the shared-site term, fix a variable \(v\) with \(a\) positive and \(b\) negative occurrences. A charge at \(v\) uses a target row \(C\), an opposite row \(D\) through \(v\), one other site \(j\in C\) and one other site \(w\in D\). The source row through \(j,w\), when present, is unique. At \(j\) its literal sign must oppose the sign in \(C\), and at \(w\) its sign must agree with the sign in \(D\). Exchanging the roles of \(C,D\) for these same two sites would require both of the reverse comparisons. Thus each unordered pair of opposite occurrences at \(v\), and each of the four choices of their other sites, pays at most once. The total charge at \(v\) is at most \(4ab\,\max(A_a,A_b)/2\), including the one-half from (1). This counts precisely the signed triangles that can increase the pairwise joint free probability.

Define \(g_k=t_kq_k-B_k\) and
\[
 H(a,b)=a\,g_b+b\,g_a-2ab\max(A_a,A_b).
\]
Summing over rows and then undoing the conditioning gives, for arbitrary degrees,
\[
               \mathbb E V\ \le\frac{s-\sum_v H(d_v^+,d_v^-)}8 .       \tag{2}
\]
The minimum of \(3H(a,b)/(a+b)\) at degrees one through eight is respectively
\[
 \frac{12}{25},\quad\frac{4443}{10000},\quad\frac{1081}{2500},\quad
 \frac{429927}{1120000},\quad\frac{234879}{700000},\quad
 \frac{16383}{56000},\quad\frac{394229}{1568000},\quad
 \frac{672601}{3360000}.
\]
Since \(\sum_v(d_v^++d_v^-)=3s\), the seventh value proves the stated bound. More generally, a literal-incidence fraction of at most \(1/40\) at degree eight, with the rest through seven, gives \(\sum H/s\ge58833043/235200000>1/4\). Arbitrarily large degrees are also allowed wherever the total in (2) exceeds \(s/4\). For example, every site may individually have degree at most seven or have at most two occurrences of its minority sign. At degree at least eight in the latter case \(3H/(a+b)\ge343/1250\). To verify this last inequality, check total degree eight and the few cases with both counts at most six directly. Once the majority count \(b\ge7\), the contribution for fixed minority \(a\le2\) is \(b(g_a-2aA_a)\), and \(b/(a+b)\) is increasing.

## Bounded random bits and a deterministic constructor

The practical constructor uses one independent fair bit and a 32-bit priority key per site, breaking ties by site name. Couple the keys to continuous ranks by truncation. The thinned repair in a target row only needs its three bits and the competitors in at most six opposing rows per active site, at most 39 sites altogether. If their key values are distinct, the thinned and continuous tests agree. One may couple the independent thinning coins too. The conditional probability of an actual discrete repair is at least the continuous thinned repair probability less \(\binom{39}2 2^{-32}\). Thus throughout the degree-seven class the discrete expected loss is at most \(3s/32-s/8192\), even using the whole tie bound on the unconditioned mean. Markov's inequality gives a strict passer with probability at least \(1/768\) per draw. Up to 1,024 trials with literal scoring give success greater than \(2/3\), in polynomial worst-case time. For the displayed mixed degree-eight allowance use 8,192 trials and the weaker loss margin \(s/65536\).

A deterministic version guarantees strict passage whenever \(\sum H>s/4\), even for larger degrees. For each originally false row use the pointwise upper bound \(1-\sum_i z_i+\sum_{i<j}z_i z_j\) for its final failure. Initially satisfied rows contribute zero. Compute the conditional expectation of the sum, successively fixing the initial bits and then choosing the next highest-priority site. At every step at least one choice is no larger than the current expectation.

Each conditional cost uses one or two active roots at a time, with at most twelve opposing rows. Inclusion-exclusion selects rows required to protect their root. For each of their outside variables and each possible initial bit, all constraints say that its priority must fall below its root if its literal is true. With the already exposed highest ranks fixed, this price is zero, one, or the smallest remaining required root rank. Average over the two bits when the site is still unfixed. In each of at most two orders of the remaining root ranks, multiply these linear factors and integrate the monomials. On \(0<u_1<\cdots<u_j<1\) the integral of \(\prod_i u_i^{e_i}\) is \(\prod_{i=1}^j(i+\sum_{h\le i}e_h)^{-1}\). The work per local term is absolutely bounded because the thinning eliminates indices above six. The number of bits, rank trials and row scores is polynomial on every input. At the end the constructed old word's actual loss is at most the conditional bound. The implementation verifies the attained loss directly. [Randomized, deterministic and physical constructors](../experiments/protected_literal_witness.py) · [Exact per-source printer transfer](sat-loss-at-five-row-private-junctions.md)

## A sharp eighth-occurrence control for one random update

Use an odd \(N>26\), with three layers \(A_i,B_i,C_i\) indexed modulo \(N\). For each \(d\in\{0,1,3,4,9,10,12,13\}\) and each \(i\), use the scope \((A_i,B_{i+d},C_{i+2d})\). Use signs \(+,+,-\) in the first four slope classes and \(-,-,+\) in the other four. The all-ones assignment passes perfectly. The graph is connected by the slopes zero and one. Distinct pairs determine their row. Three distinct rows intersecting pairwise at three different sites would give three slopes with \(d+f=2e\bmod N\). All sums lie between zero and 26, and the slopes have three base-three digits in \(\{0,1\}\), so only the equal-slope solution is possible.

Every variable has four occurrences of each sign. Conditional on a false row, its three opposing neighborhoods have disjoint exterior sites, so the exact continuous mean loss per row is
\[
       (1-q_4)^3/8
       =\frac{408964607135083}{4195092529152000}>\frac3{32}+\frac1{300},
       \qquad q_4=\frac{6413}{80640}.
\]
The same obstruction holds with 32-bit keys, since at most \(\binom{45}2 2^{-32}\) is lost in the tie coupling. Changing one site's initial bit and priority can change ownership in at most eight rows. At most 17 final bits change, hence at most 136 corrected row scores. Bounded differences on the \(3N\) independent site records gives \(\Pr[V<3s/32]\le\exp(-\Omega(s))\), also after a polynomial menu of starts. The same argument gives exponentially high passing probability on growing degree-seven inputs. This eighth-occurrence calculation concerns the single random update from a fair word.

There is an input-only perfect-word control on the same degree-eight family, also after arbitrary site switches. The signed clause-by-site matrix admits a real null vector with entries \(1,1,2\) on its three layers before switching. From the recovered signed input, take a rational nullspace basis of its Gram matrix. Add multiples of basis vectors while preserving each already nonzero coordinate and making every newly available coordinate nonzero. At most one multiplier per current nonzero coordinate is forbidden. Signs of the resulting full-support vector make every row contain both truth values because its three signed entries sum to zero. This procedure uses no layer labels. The checker returns perfect full physical words on both shuffled prints at \(N=27\).

Independent controls additionally compare 46,080 complete bit/priority updates with 138,240 literal scores, twelve conditional expectations and 160 mixed-sign two-root laws. They count 20,115 signed triangle charges on 128 signings of the 15-site Steiner system. The prior hidden-sign seven-occurrence family, a dense short-cycle input and a seven-slope family supply six scored physical outputs across 53,988 native rows. The degree-eight nullspace control scores a further 9,504 native rows. These tests establish the stated local and family guarantees. A uniform constructor or quantum decision operation on the unrestricted hard promise remains open. [Full finite replay](../experiments/check_protected_true_literals_on_pair_linear_clauses.py)

## What changes when two rows may share two variables

There is a connected family of degree **six** on which every word loses exactly \(s/8\), if repeated variable pairs are allowed. In one cell use three core bits \(x,y,z\). Partition their eight words into the five events
\[
 (y,z)=(0,0),\quad (x,y,z)=(0,1,0),\quad (x,y)=(1,1),\quad
 (x,z)=(0,1),\quad (x,y,z)=(1,0,1).
\]
For each two-bit event use the corresponding binary disjunction with a third pad literal in both polarities as two proper ternaries. Exactly one of the two rows fails on the event, for either pad value. Use one ordinary ternary at each singleton. Thus exactly one of eight printed old rows fails, and each core variable occurs six times. Link cells around a cycle by identifying the first pad of cell \(i\) with the second pad of cell \(i+1\). Each shared pad occurs four times and the third pad in each cell remains private.

Reversing every all-negative row gives an all-ones perfect word on the identical scopes and within-row signed pairs. On 31 cells the two old minima are zero and 31 among 248 rows. The checker scores both completions after shuffling both printers, across 21,824 native rows. This gives a genuine opposite-promise control for the support hypothesis, in addition to the degree-eight limitation of the priority update on pair-linear supports.
