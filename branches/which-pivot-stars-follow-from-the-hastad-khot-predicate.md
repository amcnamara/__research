# Which pivot stars follow from the Håstad–Khot predicate?

The two Boolean predicates of Håstad and Khot with \(4k+k^2\) coordinates admit an exact classification of signed coordinate projections to a pivot star. Write \(a,b\ge1\) for its numbers of positive and negative rows. Require all \(2a+2b\) exterior coordinates distinct, and allow the pivot to take its better value on each accepted input. Such a projection exists **exactly when \(\min(a,b)=1\) and \(\max(a,b)\le k\)**. This yields a direct prior hardness corollary for every star with a single occurrence of one sign. The direct projection fails for the balanced degree-30 star. The independent [all-words audit](independent-soundness-audit-of-the-balanced-pivot-reduction.md) verifies a reduction using many jointly sampled clauses in that case.

## The published promises

Work over bits, with \(1\) denoting true. In Håstad and Khot's almost-disjoint-sets predicate, \(4k\) coordinates \(F_i,G_l,S_j,T_l\) are free. The remaining \(k^2\) coordinates obey
\[
 E_{il}=F_i\oplus G_l\oplus S_{j(i,l)}T_l,\qquad j(i,l)=-i-l\bmod k .
\]
This is the acceptance condition in §3.2.1 expressed in bits, with the product of signs becoming XOR and Boolean conjunction becoming multiplication. The companion predicate in §3.2.2 has \(j(i,l)=i\). In each case \(i\mapsto j(i,l)\) is injective at fixed \(l\). We use all \(2^{4k}\) accepted tuples in reasoning about implication of predicates. [Håstad and Khot, *Theory of Computing* 1 (2005), §§3.2.1–3.2.2](https://theoryofcomputing.org/articles/v001a007/v001a007.pdf)

Austrin and Håstad identify the almost-disjoint-sets predicate as computationally useless on satisfiable instances. The remark after their Theorem 4.3 specifies the construction for which they verified the assertion. Their Theorem 4.2 transfers approximation resistance on satisfiable instances to each implied Boolean predicate. Definition 2.3 states the NP-hard perfect-versus-average promise, and §2 requires different variable names inside a source constraint. We use this published transfer for the almost-disjoint-sets version. The support classification below also holds for the companion predicate. [Austrin and Håstad, *ACM Transactions on Computation Theory* 5 (2013), §§2 and 4](https://www.csc.kth.se/~johanh/useless.pdf) · [Published article](https://doi.org/10.1145/2462896.2462897)

## Every forbidden four-coordinate pattern

On four distinct coordinates a partially specified tuple fails to extend to an accepted tuple exactly in the following case. The coordinates are
\[
 F_i,\ G_l,\ E_{il},\ D,\qquad D\in\{S_{j(i,l)},T_l\},
\]
and their specified values have \(D=0\) and \(F_i\oplus G_l\oplus E_{il}=1\). All specifications on at most three coordinates extend.

To prove this, first regard the primed coordinates \(S,T\) as fixed. Form a simple graph with a root and two shores of \(k\) vertices. A pin on \(F_i\) or \(G_l\) fixes a difference from the root to its vertex. A pin on \(E_{il}\) fixes the difference on the edge \(il\), after correcting it by \(S_{j(i,l)}T_l\). Root the Boolean labels at zero. They can be filled precisely when the XOR of the prescribed differences around each cycle is zero.

At most four prescribed graph edges have at most one independent cycle, since a simple graph with two independent cycles needs at least five edges. Every cycle includes an \(E\)-edge. If the four named coordinates include no \(S,T\) pin, setting all their values to zero yields one possible cycle correction. To toggle that correction, choose one \(E_{il}\) on the cycle. Make just \(S_{j(i,l)}\) and \(T_l\) one. Only the chosen edge contributes their product because the two indices identify \(i,l\) uniquely. Either cycle equation can thus be met. Forests extend for every choice of the primed variables.

With a primed pin present, at most three graph edges remain. A cycle must be the triangle consisting of \(F_i,G_l,E_{il}\), so exactly one primed coordinate has been prescribed. Its value blocks the necessary product precisely when it is a factor of that gate, it equals zero, and the requested triangle parity is one. This proves the classification. It also constructs a completion in polynomial time. One may enumerate the at most eight unfixed primed coordinates involved in four pins and then fill graph labels by propagation.

## The two sides of a star

Associate a pair of different coordinates and a fixed forbidden corner to each row of the pivot. That row needs its pivot literal to be true precisely at that exterior corner. A pivot can satisfy every row on every accepted source tuple exactly when, for every choice of one positive and one negative row, their simultaneous forbidden corners have no extension. This is a condition on four distinct coordinates and their four specified values.

By the classification, each such quartet contains precisely one coordinate of each of the four types \(F,G,E,\{S,T\}\). Fixing one pair on either side shows that all pairs on the opposite side have the same two types. One side therefore holds two of the three types \(F,G,E\). Any one pair of those two data coordinates fixes the name of the third data coordinate in an extendibility obstruction. For instance \(F_i,G_l\) fix \(E_{il}\), and \(F_i,E_{il}\) fix \(G_l\). Every opposing pair must contain that same third coordinate. Distinctness of all exterior names implies that this opposing side has size one.

Fix the singleton pair. If it holds two data coordinates, every multiple-side pair must use the same third data coordinate, giving size at most one. If it holds one data coordinate and one primed coordinate, the data coordinate belongs to at most \(k\) possible triangles. Within each such triangle the two complementary coordinates are uniquely determined. Thus the other side has size at most \(k\).

For attainment, fix a column \(l\) and use \(G_l,T_l\) as the singleton pair, with forbidden corner \(00\). On the other side use \((F_i,E_{il})\) at any desired \(m\le k\) different rows \(i\), each with forbidden corner \(01\). When the singleton is critical, \(G_l=T_l=0\) gives \(E_{il}=F_i\) at every row. Hence every other row is safe. Reversing the pivot exchanges its sides. All coordinates remain distinct.

The classification also excludes obtaining a balanced \((2,2)\) star by a signed projection from a conjunction of independent copies of the source predicate on disjoint coordinates, even with additional free coordinates. A nonextendible quartet must belong to a single factor because each projection of three or fewer coordinates is full. The cross quartets share pairs, so they must then all belong to the same factor. The argument concerns literal projections preserving each satisfying source tuple. Constructions with consistency gadgets or witness-dependent transformations require their own analysis.

## The prior corollary with one minority row

Let \(P'\) on the original tuple be the Boolean event that the projected \((m,1)\) star admits a pivot satisfying all its rows. The preceding construction gives \(R_k\Rightarrow P'\) for \(m\le k\). Under uniform independent tuple coordinates, \(P'\) fails precisely when the singleton is critical and at least one of the \(m\) other pairs is critical. Its failure probability is \([1-(3/4)^m]/4\).

Apply Austrin and Håstad's Theorem 4.2 to \(P'\). For each constraint keep the \(2m+2\) specified signed exterior names, compose the signs with the indicated forbidden corners, and print \(m+1\) ordinary clauses using a fresh pivot. The input convention preserves distinct names around this pivot. A failed application of \(P'\) costs exactly one printed clause after choosing the better pivot. A successful application costs zero. For every full exterior word the optimized total printed loss thus counts the failed applications. Any discarded variable names can be filled arbitrarily when applying the source NO guarantee.

Consequently the sharp NP-hard loss threshold on perfectly satisfiable versus far instances with \(m\) occurrences of one polarity and one of the other, to any fixed additive slack, is
\[
       \frac{1-(3/4)^m}{4(m+1)}.
\]
Fair independent exterior bits, followed by the best pivot in each star, give the matching expectation. Conditional expectation derandomizes it in polynomial time for fixed \(m\). At \(m=1\) the expression is \(1/32\), also implied by Håstad's perfect-completeness four-literal OR theorem. The balanced working paper fixes both sign counts to the same arbitrary integer and allows overlap between different stars. [Austrin and Håstad, Theorem 4.2](https://www.csc.kth.se/~johanh/useless.pdf) · [Håstad, JACM 48 (2001), Theorem 6.14](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf)

## Selecting a zero guard yields a solvable family

There is a simple near miss on one column. Use \(k\ge2n\) and choose disjoint pairs \((F_i,E_{il})\) on both sides. For the positive side forbid \(01\), and for the negative side forbid \(00\). Choose \(F_i=G_l=0\), \(T_l=1\) and take \(S_{j(i,l)}\) equal to one on positive rows and zero on negative rows. An accepted full source tuple now puts all \(2n\) rows at their forbidden corners. Either pivot loses \(n\) rows.

If a common perfect source assignment instead has \(T_l=0\) in every selected column of every projected constraint, then all the pairs in one star have \(F_i\oplus E_{il}=G_l\). Set the fresh pivot to \(G_l\). In each printed positive clause the XOR of the three signed literals \(p,F_i,\neg E_{il}\) is one. The negative clauses \(\neg p,F_i,E_{il}\) also have XOR one. Thus one can recover a perfect printed word using only the signed ternary clauses by solving their odd-parity equations. This works under arbitrary overlap across stars and arbitrary source literal signs. The extra guard promise restricts the resulting YES instances to a class with a deterministic polynomial-time witness constructor.

The independent checker exhausts 8,736 accepted tuples across \(k=1,2,3\) and both predicates. It compares all 234,920 signed restrictions of up to four coordinates with the graph classification and tests the competing disjoint pairs. It also runs 16,065 constructive extension tests, exhausts 87,376 asymmetric exterior words, evaluates both degree-30 column counterassignments, and solves and scores a shared signed zero-guard instance. The obstruction to a direct balanced projection and the positive asymmetric corollary hold for every \(k\). The complete balanced YES constructor and the project's conditional implication remain open. [Checker](../experiments/check_four_coordinate_projections_of_hastad_khot.py)
