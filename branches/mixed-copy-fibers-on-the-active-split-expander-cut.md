# The active cut forces mixed copy fibers on the native split walk

The original equal-rate failed-clause walk on the mandatorily split paired expander stays a linear distance from the previously exhibited balanced, macroscopic passing words with all core fibers coherent. This holds from the actual passive initializer through every polynomial number of printed steps. A quantitative bound uses the *current* cut, so a history-dependent choice of observation time is allowed. It also forces a positive fraction of the mixed fibers to contain at least three occurrences of each bit value. Balanced passing words meeting all the new inequalities exist. The probability of visiting any such word from the passive start remains open. [Printed family and calibration](active-core-sets-in-the-resplit-paired-expander.md) · [Earlier balanced passing controls](empty-receiver-traffic-before-a-native-split-walk-pass.md)

## The measured quantities

There are \(k\) sites per shore. Mark a site active when at least one occurrence on either planted core is one. Write \(R\) for the number of active sites, \(B\) for the number of directed arcs from an active site to an empty site, and \(U=\min(R,2k-R)\). The four matching lanes give indegree and outdegree two at every site. The undirected expansion assumption gives \(B\ge U/5\), since half the undirected boundary points out. Write \(G\) for the number of \(P\) sites with a nonzero core **or** guard. Dummies do not contribute to \(G\).

A fiber is mixed when it contains both zeros and ones. Let \(M_c\) count mixed core fibers and \(M\) count all mixed core, guard and dummy fibers. A fiber containing \(s\) ones out of \(d\) has minority count \(\min(s,d-s)\). Write \(H,T\) for the numbers of fibers with minority count at least two, respectively at least three. With any prescribed polynomial confidence, all of the following hold simultaneously through every specified polynomial budget, with \(e_k=O(\sqrt{k\log k})\):
\[
 M_c\ge \max(3B/10,U/14)-e_k,\qquad
 M\ge 3G/10+B/5-e_k,\qquad
 H\ge M/97-e_k,\qquad T\ge H/789-e_k.                     \tag{1}
\]
For fixed linear slack the failure probability is exponentially small in \(k\). The original threshold is \(f<\beta k\) for the registered fixed \(0<\beta\le1/2\); \(f\) scores all failed work rows and copy descents, including the correct complementary pad representatives.

## Creating and removing a mixed fiber

Use the continuous generator \(L\) with rate \(1/3\) for each native choice at a failed work row or descent. A failed cycle pad is a registered hold. A mixed fiber can become coherent in one move only by changing its unique minority occurrence. At most one neutral mark and one work mark can make that change. Its total disappearance rate is at most \(2/3\), irrespective of the exterior.

At least \(B-2M_c\) outgoing boundary arcs have a full core at the donor. An active donor with no full core has at least one mixed core and only two outgoing arcs. On each counted arc choose a row with a full donor core. Both receiving cores are empty. Every one of this failed row's three choices creates a mixed core fiber. The tail choice leaves the active set fixed. A head choice activates the receiver, whose active incoming degree was at least one. If its active incoming and outgoing degrees were \(i,o\), the cut change on activation is \(2-i-o\le1\). On any deactivation the cut can increase by at most two. Activation always creates a mixed core and removing the last one at a site always destroys one.

For \(W=M_c-aB\) take \(a=3/10\). Each charged row contributes at least \(1-2a/3\) to \(LW\). Any other creation of a mixed core has nonnegative net contribution. Destruction costs at most \(1+2a\). Consequently
\[
 LW\ge (1-2a/3)(B-2M_c)-(2/3)(1+2a)M_c=-(8/3)W.
\]
For \(W'=M_c-aU\), site activation or deactivation changes \(U\) by at most one, and \(B\ge U/5\). Taking \(a=1/14\) gives
\[
 LW'\ge(1-2a/3)U/5-(8/3-2a/3)M_c\ge-(55/21)W'.
\]

There is a second source of mixed fibers on the pinned shore. At least \(G-M\) of its nonzero core-or-guard sites have all five local fibers coherent. At each such site some local pin or guard work row is false. Coherent nonzero guards violate one of their complementary dummy rows. Coherent zero guards beside a nonzero core violate its pin. All three outcomes of a chosen such row create a mixed fiber while preserving the active sites and \(G\). These rows are distinct from the arc rows above. A site with all-zero cores and guards can enter \(G\) only through an incoming head birth. With \(c=3/10,\ a=1/5\), write \(V=M-cG-aB\). Each charged arc gives at least \(1-2(c+a)/3\); a destroyed mixed fiber contributes at worst \(-1-2a\), since it can only leave \(G\) unchanged or smaller. Other creations contribute nonnegatively. Thus
\[
 LV\ge G+(1-2(c+a)/3)B-(11/3-4c/3)M
     \ge -(49/15)V .
\]
The two positive remainders are \(G/50+B/75\). Counting active \(P,Q\) sites as \(a_P,a_Q\), the number of internal directed arcs is at most \(4\min(a_P,a_Q)\), so \(B\ge2|a_P-a_Q|\). Hence \(G\ge a_P\ge R/2-B/4\). In particular (1) gives \(M\ge3R/20+B/8-e_k\), including balanced occupations on both shores.

## Excursions three copies deep

Let \(w\) be the true number of failed work triples. At most \(8G\) local rows fail. Active-to-empty arcs fail at most \(2B\) rows. Every other failed arc has an active receiver with no full core since its two heads are zero. There are at most \(M_c\) such receivers and four incoming work rows per receiver. A homogeneous fiber can become mixed only by a work flip. These deterministic observations imply
\[
 LM\le w\le8G+2B+4M_c\le(92/3)M-(80/3)V .
\]
From a fiber with a single minority occurrence one neutral choice increases its minority count to two. A fiber at depth two can drop to depth one by at most four choices, one neutral and one work mark for each minority occurrence. Only a depth-one fiber can enter the count \(H\), by at most eight choices including its single enlarging neutral move. From depth two at least one neutral choice goes to depth three. At depth three, at most twelve choices return to depth two, allowing both directions in a tied six-cycle. All cycle widths are six, seven or eight. Therefore
\[
   3LH\ge M-5H,\qquad 3LH\le8M,\qquad 3LT\ge H-13T.
\]
Now \(3L(H-M/97)+5(H-M/97)\ge(80/97)V\). In turn
\[
 3L(T-H/789)+13(T-H/789)\ge(776/789)(H-M/97).
\]
This gives the last two time-uniform comparisons of (1).

At the canonical initial clone word \(R=2k,B=U=0\), \(M_c=4k,M=H=7k\), and \(T\ge2k\). The original passive draw has at most \(k/100\) second-center departures except with probability at most \(2^{1-9k}\). Each edit changes a depth count or \(G,R,U\) by at most one and changes \(B\) by at most two. Every displayed charge thus starts positive with exponential confidence. [Passive comparison and clone values](receiver-protection-in-the-unit-rate-split-walk.md)

For completeness, each charge \(Z\) has bounded jumps, total mark rate at most \(64k\), and an inequality \(LZ+aZ\ge0\) or \(LZ+aZ\ge cY\), with \(a>0,c\ge0\) and \(Y\) an earlier charge. Stop before \(Y<-\eta k\) if needed. In the band \([-u k,-u k/2]\) the drift is at least \((au/2-c\eta)k\). Choose \(u\) a sufficiently large multiple of \(\eta\), and a small positive exponential tilt proportional to \(u\). Taylor's inequality for bounded jumps makes the negative exponential of \(Z\) a supermartingale until band exit. Dividing the generator by the native registration rate preserves its sign. Each downcrossing from the upper edge has probability \(e^{-\Omega(u^2 k)}\), including a bounded entrance overshoot. Union over at most polynomially many entries and apply the charges in the order above. Taking successive fixed multiples of \(\sqrt{(\log k)/k}\) gives (1).

## Which passing words are affected?

Consider balanced configurations made by filling one whole core at each of a positive density of disjoint matched donor pairs and leaving all other occurrences zero. These previously supplied full donors on both shores and empty receivers at the same time. They have \(M_c=0\). At any such word, reaching the region \(M_c-3B/10\ge-e_k\) takes at least \(3B/16-O(e_k)\) bit edits, because the charge changes by at most \(8/5\) per edit. On a balanced family with both \(R\) and \(2k-R\) linear, that distance is linear. More generally a word with linear \(R\) and no fiber containing three of each bit is a linear distance from passive trajectories with overwhelming probability, by (1).

There are balanced passing controls at the same calibrated threshold satisfying (1). Use \(j\) disjoint adjacent donor pairs from the earlier construction, with one whole first core per donor. In the second core of every donor additionally put three consecutive *positive inlet* occurrences at one. Each added run costs one descent, cannot create a failed pin or outgoing work row, and may satisfy an incoming row. Thus \(f\le6j\), \(R=2j\), \(G=j\), \(B\le4j\), and \(M_c=M=H=T=2j\). One may take any sufficiently small fixed positive density of disjoint pairs with \(6j<\beta k\). The control can retain the full donors and empty receivers of the previous test. The time-uniform inequalities exclude entire neighborhoods of the coherent configurations. The probability of reaching a sufficiently sparse population or these mixed balanced populations remains unresolved.

The checker exhausts all 448 words on the three cycle widths, compares 4,992 possible work and neutral marks locally, checks cut changes at every neighbor count, and evaluates the actual marked generator on 171 complete printed configurations. On a 128-site-per-shore instance the two balanced controls have losses 20 and 30 below cutoff 64, with mixed-core counts zero and ten. [Cut and depth measurements](../experiments/mixed_fibers_at_the_split_walk_boundary.py) · [Literal generator checks](../experiments/check_mixed_fibers_at_the_split_walk_boundary.py)

    python3 -B experiments/check_mixed_fibers_at_the_split_walk_boundary.py
