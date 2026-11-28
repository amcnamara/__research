# Forests of jointly projected ternary tests

On a connected degree-four YES family, exact joint minimization of every small interior leaves a positive density of genuine ternary tests. A uniform zero word of **any** maximal incidence forest of the merged projected tests passes the original printed verifier with probability below \((199/200)^k\), where \(k\) is the number of cells. This includes restoring every saved minimizer, copying to the mandatory occurrence fibers, choosing the padding, and applying the public sign gauge. The projected clauses on the same inputs admit a recognizable Horn renaming and a deterministic perfect word. [Binary-grid control and prior bounded elimination](a-clause-forest-after-bounded-exact-variable-elimination.md)

## Exact joint projection

Start from signed binary implication contraction and the earlier exact elimination of sites in at most two tables with at most three effective neighbors. Mark every remaining site in at least five distinct cost tables. Remove the marked sites from the primal graph. For each complementary component of at most four sites with at most three marked neighbors, enumerate its true minimum and a minimizing interior word at every boundary assignment. Keep the original hub-only terms. Sum costs at equal boundary scopes, intersect their zero sets, remove inessential axes of the zero indicators and merge any resulting equal scopes. Nonnegative costs make intersection equivalent to a zero total. Keep the cost tables for scoring even when a zero indicator loses an axis.

If only unary and binary tests remain, solve their forbidden patterns by binary implication and restore a full word. Otherwise take a maximal incidence forest of whole zero tests and draw uniformly from its satisfying hub words. Isolated hubs are fair. The reconstruction first restores each jointly minimized component, then the earlier single-site eliminations and signed classes. At **every** hub assignment it attains the sum of the original component minima and hub costs, including costs of discarded tests. [Joint projection, forest law and signed reconstruction](../experiments/joint_projection_clause_forest.py)

## Two-site interiors and three marked neighbors

Take a connected simple graph \(H\) on \(k\ge3\) cells with maximum degree four. Each cell has two common sites \(a,b\), and \(D=32\) distinct tips \(z_j\). For every tip use two new sites \(d,e\). With \(M=256\), interleave \(M\) copies of \((a,b,d)\) and \((\neg d,z_j)\), then add
\[
       (\neg d,e),\qquad(\neg e,z_j),\qquad(\neg e,z_j,a).
\]
Each of \(d,e\) is in three distinct cost scopes. At \(a=b=z_j=0\), the first two weighted rows cost at least \(M\) for either \(d\). The unique minimizing pair is \(d=e=0\), losing exactly the \(M\) first rows. At every other boundary there is a zero filling. If \(z_j=0\) take \(d=e=0\). If \(z_j=1\) take \(d=e=1\). Thus the projected cost is precisely \(M{\bf1}_{a=b=z_j=0}\); its zero indicator depends on all three sites. There are three minimizing pairs when \(z_j=1\) and \(a\lor b=1\), and one in each other boundary case.

For \(h=a,b\) attach 16 private sites \(y\) apiece by the binary row \((\neg h,y)\). Give each tip six such sites, for \(F=224\) per cell. Put these \(y\)'s in one cyclic order. For each neighboring pair \(y,y'\) introduce \(r\) and the three clauses
\[
                       (y,r),\quad(y',r),\quad(\neg y,\neg y',\neg r).
\]
They determine \(r=\neg(y\land y')\) uniquely. Each \(y\) is now in five distinct tables, and each \(r\) in three. Joint projection removes all these NAND costs while retaining the \(y\)'s. Across cells include \((\neg a_i,\neg a_j)\) on each edge of \(H\).

The binary implications have no nontrivial strongly connected component in this presentation. The positive paths through \(d,e,z_j\) run toward \(y\), with reversed paths on negative literals. The cross links lead from \(a_i\) to negative common sites, which are sinks. The NAND binary arcs leading from a negative site to a positive \(r\) or \(y\) also terminate there. All original sites appear in at least three distinct quotient tables, so the bounded single-site elimination makes no move in any order. The remaining off-hub components are exactly the two sites \(d,e\) of each tip and the individual NAND outputs. Taking \(a=b=0\), all tips and field sites one, and the indicated fillings gives a perfect source word.

## What the uniform forest sees

Every maximal forest retains every \((\neg h,y)\), since \(y\) has no other projected test. It retains at most one three-site test per cell, since two would share \(a,b\) and form an incidence cycle. The binary links outside the cell always allow \(a=0\). These facts hold for every forest order, including one chosen using the entire input.

Fix a forest and any extendible values in other cells. Summing the leaf values gives a relative factor \(u=2^{-16}\) for each common one and \(v=2^{-6}\) for each tip one. At \(a=b=0\), satisfying a possible retained test costs at worst \(v/(1+v)=1/65\) of the unconstrained tip mass. The other three common assignments have relative weights summing to at most \(2u+u^2\) times that unconstrained mass. When the common bits are both zero, each of the at least 31 untested tips is independently zero with probability \(64/65\). For the fraction \(Y_i\in[0,1]\) of the cell's 32 native projected tests which fail, this proves
\[
 \mathbb E[Y_i\mid\text{other cells, forest}]
 \ \ge\ p=\frac{31}{32}\frac{64}{65}\frac{1}{1+65(2u+u^2)}
 =\frac{266287972352}{279726657665}>\frac{19}{20}.
\]
The bound survives conditioning on any previous cell observations by averaging. In particular \(\mathbb E[2^{-\sum_iY_i}]\le(1-p/2)^k\), by \(2^{-y}\le1-y/2\) on \([0,1]\) and successive conditioning.

## Printed clause budget and native passage

There are \(T=8448k\) ternary rows and \(B=8928k+|E(H)|\) binary rows before occurrence reduction. For a degree-four presentation divide each site of degree \(d>4\) into consecutive chunks of at most two occurrences and join its chunks by a directed cycle of binary implications. These cycles contract back to the given sites. Interleaving the two heavy rows gives each repeated row a different \(d\)-chunk, so the new work clauses are distinct. The numbers of high-site occurrences in a cell are \(8240+\deg_H(i)\) at \(a_i\), 8208 at \(b_i\), 264 per tip, 513 per \(d\), and five per \(y\). The \(e,r\) sites each have degree three. Thus the additional binary count is
\[
 L=21344k+\sum_i\lceil\deg_H(i)/2\rceil .
\]
All work names have at least two occurrences. The mandatory public split puts one consistency implication per occurrence, then padding doubles every binary row. The final printed count is
\[
 m=7T+6(B+L)=240768k+6\bigl(|E(H)|+\sum_i\lceil\deg_H(i)/2\rceil\bigr)
      \le240792k.
\]
All printed clauses are proper and distinct, with maximum occurrence six. Coherent occurrence clones satisfy the consistency implications, and a failed binary work clause loses one padded row for either pad value. Public gauging preserves every native loss. In particular the printed loss is at least \(MD\sum_iY_i\). For each failed projected ternary its unique minimum loses \(M\) original ternaries on disjoint printed occurrence sites.

The original verifier has \(s=7m,\ gs\le m/32\). Since \(m/(32MDk)\le30099/32768<23/25\), the exponential-moment bound gives
\[
 \Pr[\text{printed loss}<gs]\le
  [\,2^{23/25}(1-p/2)\,]^k < (199/200)^k .
\]
Raising the last comparison to the 25th power gives an integer check. The size is linear in \(k\) with all strengths and construction constants fixed. The family includes square grids and arbitrary connected degree-four cell graphs. The cell graph survives as a minor of the projected incidence graph through the \(a\)-links. A template-retaining complete frontend can use these recognizable YES inputs alongside its ordinary gap reduction.

An additional \(\delta k\) edits to the printed assignment can repair at most \(\delta k\) of the counted ternary failures. For any fixed \(\delta<MDp-240792/32=273.688\ldots\) the conditional mean still exceeds the required fraction by a constant. Using \(e^{-tY_i}\le1-(1-e^{-t})Y_i\) with sufficiently small positive \(t\) gives exponential failure again. Even an exogenous enlargement of the retained forest by \(\delta'k\) further tests leaves at least \((1-\delta')k\) ordinary cells, as only a new ternary test can invalidate a cell's conditional bound. The same argument works for each fixed \(\delta'<1-240792/(32MDp)=0.03509\ldots\).

For \(A\) fresh attempts, possibly choosing each forest from earlier draws, the passing probability is at most \(A(199/200)^k\). On sufficiently large YES images the physical probability of the passing event is at least \(1-8\,2^{-3N/64}\). Any full proposal retaining a selected attempt therefore has relative second moment at least \((1-8\,2^{-3N/64})^2(200/199)^k/A\). [Original center law and verifier](checking-the-free-copy-of-the-augmented-endpoint-ring.md)

## Counting minimizing interiors and recognizing a passing class

The obstruction also holds if the hub draw is weighted by the actual number of minimizing interiors on every component, including omitted ternaries. This samples uniformly over hub words satisfying the forest together with their minimizing interior extensions. NAND interiors are unique. At \(a=b=0\), each tip multiplicity is one even when its test fails. At any other common assignment only tip one can have multiplicity three. After summing the tips, the earlier bound on the other three common assignments increases by at most \([(1+3v)/(1+v)]^{32}=(67/65)^{32}\). Thus the conditional mean remains at least
\[
 \frac{31}{32}\frac{64}{65}
   \frac{1}{1+65(2u+u^2)(67/65)^{32}}>189/200 .
\]
The same proof bounds native passage by \((999/1000)^k\). Counting minimizers only at a fixed selection of the components gives the same upper bound.

For a constructive control, replace each merged zero relation by clauses excluding its minimal partial assignments with no satisfying extension. There are at most three axes, so direct enumeration suffices. A common Horn renaming is testable by binary implication. For each pair of literals in one clause, prohibit the flips that leave both positive. Renaming with a satisfying flip word makes every clause Horn, so forward chaining finds a model on YES. Undo the signs and restore the stored interiors. In the templates one possible renaming flips \(b\), every tip and every \(y\), leaving \(a\) unchanged. The shared-hub ternaries, the field implications and every link are then Horn. The implementation discovers its own flips on signed and relabeled inputs. [Lewis, *Renaming a Set of Clauses as a Horn Set*, JACM 1978](https://doi.org/10.1145/322047.322059)

The checker compares 128 interior words at fixed boundaries, all 256 ternary zero relations, four binary-grid witness reconstructions and 1,728 finite forest controls. Eight full draws were scored against 1,501,648 printed clauses, including signed grid inputs. The large three-cell degree-four control has 722,340 actual printed clauses. One draw lost 23,040 against the upper native cutoff 22,573.125. [Literal constructors, conditional counts and printed scores](../experiments/check_joint_projection_clause_forest.py)

    python3 -B experiments/check_joint_projection_clause_forest.py
