# First-inversion restrictions preserve the matching deficiency

The restriction in 9d8c1b9b removes one shared NOT from a circuit for ordinary bipartite perfect matching. Its two branches preserve the *exact* deficiency of every surviving matrix. This gives a lower bound even when the circuit may answer arbitrarily on nearly perfect graphs. The proof below uses a minimum vertex cover to check every retained old edge and gives a finite choice of side lengths. [Original total-function theorem](shared-negation-lower-bounds-for-ordinary-bipartite-perfect-matching.md)

Let \(\nu(G)\) be the maximum matching size and let \(\delta(G)=n-\nu(G)\) on two named shores of size \(n\). Let \(L_j(n,d)\) be the minimum size of a deterministic, single-output Boolean circuit accepting all matrices with \(\delta=0\) and rejecting all with \(\delta\ge d\), for \(1\le d\le n\). AND and OR have fan-in two. The inputs are ordinary adjacency bits and constants. At most \(j\) internal NOT gates are allowed, with arbitrary fanout and an optional fixed final complement.

**Theorem.** Put \(b=\lfloor n/2^j\rfloor\). For absolute \(c,C>0\), if \(1\le d<b\) and \((b-d)/\sqrt b\ge C\), then
\[
                       L_j(n,d)\ \ge\ 2^{c(b-d)/\sqrt b}.
\]
For \(d=1\) this recovers the total-function lower bound. For \(d\le (1-\epsilon)b\), with fixed \(\epsilon>0\), the exponent is \(\Omega_\epsilon(\sqrt b)\). The external lower-bound input is Rao's September 2026 preprint. [Rao, Theorem 1 and §3](https://homes.cs.washington.edu/~anuprao/pubs/matchinglowerbound.pdf)

## Checking every edge of the upward restriction

Fix a maximum matching \(F\) of size \(r\le k-m\) in an arbitrary old graph \(Z\) of side \(k\). Each shore has \(k-r\) unmatched vertices. Every edge between two such vertices is absent, since it could be added to \(F\). Select any \(m\) unmatched vertices on each side as free names. Pair the other unmatched vertices bijectively to obtain a matching \(J\), possibly empty. For a completely arbitrary \(m\)-by-\(m\) matrix \(Y\), form \(H(Y)=Z\cup J\cup Y\) at the selected names. All \(m^2\) free input positions are distinct and unpinned.

By the bipartite matching–cover theorem, \(Z\) has a vertex cover \(C\) of size \(r\). Its \(r\) vertices must cover all \(r\) disjoint edges of \(F\). Hence \(C\) uses exactly one endpoint of each of those edges and is disjoint from all the unmatched vertices. Take \(C\), one endpoint from every edge of \(J\), and a minimum cover of \(Y\). These disjoint sets cover \(H(Y)\), including old edges joining a free vertex to a matched vertex. The matching obtained from \(F,J\) and a maximum matching in \(Y\) attains their total size. Thus
\[
                     \nu(H(Y))=k-m+\nu(Y).
\]
This works when \(k-r=m\), so that all unmatched vertices are free. For an installation above \(Z\) with this exact rank shift, \(r\le k-m\) is necessary already at \(Y=0\). Maximality alone is insufficient. On the two-by-two graph with edges \(00,01,10\), the single edge \(00\) is maximal while the other two form a perfect matching.

## The value entering the first NOT

Write \(B(k,p)\) for the monotone size needed to accept every perfect side-\(k\) graph and reject every graph with \(\nu<p\). For \(k\ge m\ge\max(2,d)\) the original graph restriction yields
\[
             L_{j+1}(m+k,d)\ \ge\ \min\{B(k,k-m+1),\, L_j(m,d)\}. \tag{1}
\]
Start with a circuit smaller than \(B(k,p)\), where \(p=k-m+1\), and pin cross-block bits to zero on \(\operatorname{diag}(X_m,Z_k)\). If the circuit uses no internal negation, pin \(Z\) to the identity and retain \(X\). Otherwise the input \(g\) of its first internal NOT in topological order is monotone. With \(X\) complete, \(g(\mathbf1,Z)\) has size below \(B(k,p)\), so it must miss a perfect graph or accept a graph with rank below \(p\).

- On a missed perfect \(Z\), decrease \(X\) to any matrix \(Y\). Monotonicity fixes \(g=0\) throughout the cube, and the total graph has rank \(k+\nu(Y)\).
- On an accepted \(Z\) of rank \(r<p\), keep \(X\) complete and increase \(Z\) to \(H(Y)\). Monotonicity fixes \(g=1\) throughout this cube, and the total graph again has rank \(k+\nu(Y)\).

In either branch the large deficiency equals \(m-\nu(Y)\) identically. Substituting the resulting constant for the first NOT on every outgoing wire preserves every promised output and removes one gate. This proves (1). At zero internal negations, an output-complemented monotone circuit would be antitone, whereas the empty matrix requires zero and the complete matrix requires one.

Kardeş's Lemma 2.1 gives the first-gate argument for two independent recursive inputs and a fresh input combined by majority. The graph installation supplies an unrestricted matching submatrix in one original adjacency graph. In Rao's Theorem 1 the rank threshold is strictly smaller than the positive matching size. Here \(p<k\) follows exactly from \(m\ge2\). Rao's positive distribution already uses a fixed bipartition. In §3 the displayed negative test has a vertex cover of the sampled size. To implement \(\nu<p\) directly in that test, use size \(p-1\) and ignore same-shore edges. The resulting graph has rank at most \(p-1\). For \(p\ge2\) this costs at most a factor two in the exponent. Keeping size \(p\) can put the negative example exactly on the unconstrained boundary. [Kardeş, Lemma 2.1](https://arxiv.org/html/2612.00464v1#S2) · [Rao, Theorem 1 and §3](https://homes.cs.washington.edu/~anuprao/pubs/matchinglowerbound.pdf) · [Rao revision history](https://eccc.weizmann.ac.il/report/2026/129/)

## Integer side lengths and the promised gap

Take integers \(s\ge2\), \(1\le t\le s\). Start at \(m_0=s\). Given \(m=m_i\), take the least integer \(a\ge0\) satisfying
\[
                      2s(a+1)^2\ \ge\ t^2(m+a),
             \qquad k=m+a,\quad p=a+1,\quad m_{i+1}=2m+a. \tag{2}
\]
Then \(p/\sqrt k\ge t/\sqrt{2s}\). The ratio \((a+1)^2/(m+a)\) increases in \(a\) for \(m\ge2\), and for a fixed \(a\) it decreases as \(m\) grows. Therefore the least permissible \(a\) is nondecreasing in \(m\). Greedy choice in (2) minimizes every intermediate side among schedules with this specified per-level inequality.

To bound the cumulative side, \(\lceil t\sqrt{m/s}\rceil-1\) already satisfies (2). Indeed it is less than \(t\sqrt{m/s}\le m\), and its successor is at least \(t\sqrt{m/s}\). Consequently
\[
           \sqrt{m_{i+1}}\le\sqrt2\,\sqrt{m_i}+\frac{t}{2\sqrt{2s}}.
\]
Divide the \(i\)th update by \(2^{(i+1)/2}\) and sum the geometric series. With \(\lambda=(2+\sqrt2)/4\), this gives
\[
          m_j/2^j\le(\sqrt s+\lambda t/\sqrt s)^2
                  \le s+(2\lambda+\lambda^2)t < s+\tfrac52 t.
\]
Taking \(t=s\) gives \(m_j<(7/2)2^j s\) for the total-function schedule with per-level target \(p^2/k\ge s/2\).

For the deficiency promise choose \(t=\lfloor 2(b-d)/7\rfloor\) and \(s=d+t\). The theorem's constant \(C\) can ensure \(t\ge1\) and \(t/\sqrt s\) sufficiently large. The last display gives \(m_j\le 2^j(d+7t/2)\le n\). At the base, a monotone promise circuit separates the rank threshold \(p_0=\min(t+1,s-1)\) from a perfect matching. Indeed \(t\le p_0<s\), and every graph below \(p_0\) has deficiency at least \(d\). Applying Rao gives \(L_0(s,d)\ge 2^{\Omega(t/\sqrt s)}\). The same absolute exponent order applies at every step of (1) by (2). Padding with an identity block preserves the deficiency at side \(n\). Finally \(s\le b\) and \(t=\Omega(b-d)\) in the stated regime. This proves the theorem.

For size at most \(n^D\), this entails \(b\le O_D(d+\log^2 n)\). If \(b\le2d\) the estimate is immediate. Otherwise \(b-d>b/2\) and the bound, or the constant-size exception to its hypotheses, gives \(b=O_D(\log^2 n)\). The case \(d=1\) recovers the lower bound \(\log_2 n-2\log_2\log_2 n-O_D(1)\) on the number of NOT gates. Unrestricted bipartite matching is in P. A claim about unrestricted P versus NP would require a further simulation or lower-bound argument.

## Reproduction

The independent checker minimizes \(|[k]\setminus S|+|N(S)|\) over all subsets of rows and constructs the vertex cover attaining the minimum. It calls the parent's literal installation and checks every free bit as well as the resulting rank. Across the eligible graphs through side four, it checked 400,464 free matrices in 12,967 complete embedded cubes, including 10,710 cubes with no residual pairs. On two larger graphs it kept every old edge through a specified row or column and tested all 131,072 free matrices. A second control tried all 168 monotone functions on four measured input positions, checking 89,792 downward and 60,032 upward values. The integer controls cover 6,596 total-function levels and 34,146 deficiency-promise levels. [Independent checker](../experiments/check_hall_covers_after_the_first_matching_inversion.py)

The parent checker ran independently from its signed 9d8c1b9b archive, including 633,886 installations and the 11,815-gate matcher with a shared first wire. Lean 4.19.0 at trust zero checked the parent's additivity lemma with axioms propext and Quot.sound. The circuit argument, the side estimates and the rank-gap extension above are paper proofs. Catalogue family 040. [Parent checker](../experiments/check_first_negation_on_total_bipartite_matching.py) · [Lean declaration](../lean/UnmatchedRowsAndColumns.lean)
