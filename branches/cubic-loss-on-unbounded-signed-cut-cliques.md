# Cubic clause loss in a large block of the signed pair graph

Let a nonempty connected ordinary E3SAT input have \(s\) clauses on \(n\) used variables. Each clause uses three different variables. Signs, repeated clauses and variable occurrences are arbitrary. Let \(p\) count the occurrences of unordered variable pairs after the first occurrence of each pair. Write \(d=(s/2+p-n)_+\).

**Theorem.** In deterministic time \(2^{O(d+1)}\operatorname{poly}(s)\) one can return a word losing strictly fewer than \(3s/32\) original clauses or return a word of certified minimum original loss. In particular, for every fixed \(C\), there is a worst-case polynomial-time constructor on all inputs which passes on every satisfiable input with \(d\le C\log_2(s+2)\). It takes the signed clauses as input. It also works from either complete five-row print after arbitrary site renaming, site switching, row shuffling and reordering the literals of each row. The physical assignment returned has the actual old loss.

This removes the maximum-clique-size hypothesis from the earlier sparse constructor. The new case is an arbitrarily wide complete block, with clauses meeting old marked sites, repeated pair paths, and unconstrained signed attachments. The general hard promise still requires a verified operation at unrestricted excess. [Previous signed-cut construction](a-signed-cut-or-an-exact-clause-forest-at-the-ordinary-cutoff.md) · [Native verifier and hard promise](sat-loss-at-five-row-private-junctions.md)

## Four original words from a clique and its attachments

Form a connected simple signed graph \(G\) by retaining one direct edge per old pair. Replace each further occurrence by a path through its own new vertex, with the XOR of its edge preferences equal to the desired old preference. Write \(m=3s+p\), \(N=n+p\), \(F'\) for satisfied graph edges, and \(F\) for opposed literal pairs in the old clauses. On **every** extension, \(F\ge F'-p\). Every old triple spans a triangle of direct edges, including triples with duplicated pairs.

Let \(v_0=\lfloor(3s-1)/32\rfloor\), \(Q=2(s-2v_0-1)+p\), \(k=\max(0,4Q-2m-N+1)\). The constructive signed Max Cut reductions give a cut meeting \(m/2+(N-1)/4\), plus one quarter per unit of earned reward. Reaching \(Q\) ensures that one global orientation passes, since \(F/2\) counts nonmonochromatic clauses. If both orientations miss, \(k\ge1\) and the marked vertices form a set \(S\) of size \(r\le3(k-1)\). In \(G-S\) the biconnected blocks are cliques and each block of size at least four switches to all edges preferring disagreement. The implemented early stop at three vertices only affects blocks of size at most three. In reverse, a removed unmarked clique is isolated or meets the surviving unmarked graph in one articulation. For the thresholds used below, direct substitution gives \(k\le d+9\) and \(s/2+p-n+1\le k+8\). The predecessor implements the seven reductions and their cut backtraces. We use Crowston, Gutin, Jones and Muciaccia, April 2013 v2, Theorem 4 and Lemmas 5–6, subsequently published in *Theoretical Computer Science*. [Primary theorem](https://arxiv.org/pdf/1212.6848v2) · [Previous implementation](../experiments/signed_cut_or_clique_forest_on_ordinary_triples.py)

Take a largest clique \(B\) of unmarked old vertices and put \(b=|B|\). Suppose \(b\ge4\). Each new vertex has degree two, so \(B\) is also a full block in \(G-S\). An extra occurrence of a pair internal to \(B\) has its path vertex in \(S\). Otherwise that vertex and \(B\) would form a biconnected subgraph which cannot be a clique. There are at most \(r\) such extra occurrences.

In the full graph \(G-B\), a component avoiding \(S\) touches exactly one vertex \(u\in B\). Indeed two contacts would make an ear joining distinct vertices in the block of \(G-S\). On this component together with \(u\) use the signed-cut lower bound, and fix its bits relative to the bit at \(u\). Later complement the entire attachment whenever \(u\) flips. Write \(U\) for \(B\) and all these attached vertices. The remaining vertices form \(c\le r\) components, each meeting \(S\). Fix a cut in each of them. First remove the \(L\) new path vertices of degree one in these components, counted in total. Each is adjacent to an old vertex. Meet the signed-cut lower bound on the remaining connected core and restore every removed vertex to satisfy its one edge. An isolated marked vertex stays as a singleton core. Restoring a leaf gives \(1/4\) above the ordinary lower bound for its component.

In the switched clique take *any balanced cut* (the side sizes differ by at most one). It earns \(\lfloor b^2/4\rfloor\ge\binom b2/2+(b-1)/4\). The cuts in the attachments agree at their articulation after a possible global flip, so the same lower bound adds across \(U\). Between \(U\) and its exterior, try both relative orientations. Their mean cross-edge score is exactly half the number of cross edges. Altogether
\[
  \tfrac12(F'_++F'_-)\ \ge\ m/2+(N-1-c+L)/4 .
\]

For an old site let \(X_v=(-1)^{x_v}\), and for a literal let \(Y_i=X_{|i|}\operatorname{sgn}(i)\), so \(Y_i=+1\) when the literal is false. The ordinary loss \(V\) has the identity
\[
  V(x)=s/2-F(x)/4+O(x)/8,\qquad
  O(x)=\sum_{(i,j,h)}(Y_i+Y_j+Y_h+Y_iY_jY_h).
\]
Write \(O=H+A\), where \(A\) contains exactly the terms odd under a flip of all of \(U\). The two relative orientations give \(H+A,H-A\). Trying the global complement of each also negates its entire odd score. Their mean absolute value is at least \(|A|\). Using \(F\ge F'-p\) gives the following certificate for the **best of four actual old words**.
\[
 \boxed{\quad 16\min V\ \le\ 2s-n+p+1+c-L-2|A| .\quad}                 \tag{1}
\]
Thus \(L+2|A|>s/2+p-n+1+c\) suffices. This step accounts for arbitrary signs on the cut between the two regions.

## Isolating original cubic coefficients

Put \(K=k+r+9\), and suppose \(b\ge16K\). The right side of the sufficient test is less than \(K\). If \(L>K\), (1) works already. Otherwise \(L\le K\). Let \(N_j\) count original clauses containing exactly \(j\) sites of \(B\). In a clause counted by \(N_2\) the third site must be an old marked site. If it were unmarked, its direct edges to both clique sites would put it in \(B\). The \(2N_2\) crossing pair occurrences in these rows have at most \(br\) distinct pairs. For an extra occurrence between a clique vertex and a marked old site, the corresponding path vertex is a leaf in the component of that marked site after removing \(B\). Hence \(2N_2\le br+L\). Internally
\[
  3N_3+N_2=\binom b2+p_{BB},\qquad 0\le p_{BB}\le r.
\]
Discard every internal row that repeats a pair of another internal row. An internal pair with multiplicity \(t\ge2\) costs at most \(t\le2(t-1)\) rows, so at most \(2r\) rows are discarded. The remaining \(T\) triples share at most one site pairwise, with
\[
 T\ \ge\ [b(b-1)-br-K]/6-2r\ \ge\ b^2/8 .
\]
For the last inequality use \(b\ge16K\), \(r+1\le K\) and \(K+12r\le13K\).

Pair the \(b\) vertices uniformly, adding one dummy if \(b\) is odd. Within each pair give the two switched vertices opposite bits and choose the orientations independently. A triple is isolated if it meets three different pairs and no other retained triple occupies the same three pair indices. For any retained triple the following sum bounds the expected number of charges against it for nonisolation.
\[
 \frac3{b-1}+\frac3{b-3}+\frac{b}{(b-3)(b-5)}\ \le\ \tfrac12
 \qquad (b\ge32).
\]
The first term counts a matched pair within the triple. At most \(3(b-1)/2\) other triples share a vertex. For each, collision requires one of two specified matchings of their remaining four sites. There are at most \(b(b-1)/6\) disjoint triples. Collision with one of them requires one of six specified matchings of six sites. Specifying \(j\) disjoint pairs in a uniform matching of \(M\) points costs probability \([(M-1)(M-3)\cdots(M-2j+1)]^{-1}\).

Consequently a matching leaves at least \(T/2\) retained triples isolated. It can be found deterministically. Start with \(T\), subtract one per within-triple pair event and two per collision bijection on an unordered pair of triples. The resulting score lower-bounds the actual isolated count. Under a partially exposed matching, the contribution of every compatible event is its charge times the displayed probability for its remaining unexposed pairs. At each step choose a partner of the first free site maximizing the conditional expected score. The list contains \(O(s^2)\) events of size at most three. Rational arithmetic, the number of partner trials and the full running time are polynomial.

A retained isolated triple contributes a coefficient of magnitude one to \(A\) on three independent pair signs. A discarded triple can affect at most one such coefficient. A cubic term using vertices in the exterior and odd under the relative flip has only one vertex in \(U\), so it gives a linear term after the exterior is fixed. A row internal to \(U\) containing a site of an attachment has all its sites attached to the same root, by its direct triangle and the single attachment contact. It too gives at most a linear term. Thus at least \(b^2/16-2r\ge b^2/32\) distinct degree-three coefficients survive. Orthogonality of the sign monomials gives
\[
                   \mathbb E A^2\ \ge\ b^2/32 .
\]
Fix the pair signs one at a time, always retaining the larger conditional square expectation. It is the sum of squares of the remaining multilinear coefficients. The resulting \(2|A|\ge 2b/\sqrt{32}>K\) proves strict passage by (1). All four actual losses can be scored directly.

## Small blocks and the running-time bound

If the largest old unmarked clique has \(b<16K\), use exact min-sum elimination on the original ternary factors. Eliminate simplicial unmarked old sites first and the old part of \(S\) last. The bag size is at most \(r+\max(1,b)=O(k+1)\) by the residual clique forest. Backtracking gives the exact old optimum, including on a NO input. This also handles an empty unmarked graph. Thus a large block supplies a passing word on every signing, while the small-block computation suffices on every satisfiable signing. The public bounded implementation tries five fixed matchings as cheap literal tests, uses the conditional matching whenever the large-block proof needs it, and caps the exponential computation at fixed logarithmic \(k\) or fixed logarithmic measured bag size. A limit return is explicit outside coverage. The printer decoder recovers the signed old rows, and the canonical per-row completion transfers any returned word's cost exactly on both prints. [Constructor and full-word entry point](../experiments/cubic_witnesses_in_unbounded_signed_cut_cliques.py) · [Printer decoder](../experiments/recovering_signed_five_row_paths.py)

## A growing failure of the earlier width cap

For \(b=2^j-1\), take the nonzero vectors of \(\mathbb F_2^j\). The triples \(\{u,v,u+v\}\) partition the edges of \(K_b\). All literals within a row have one common polarity. Every balanced cut has exactly \(M=(b-1)(b-3)/24\) monochromatic triples, since each nonmonochromatic triple contains two separated pairs. For sufficiently large \(j\), attach pendant triangles with two fresh sites each to bring the total to \(s=\lfloor32\lfloor M/2\rfloor/3\rfloor\). Then \(p=0\), \(n=b+2(s-b(b-1)/6)\), and \(s/2-n\) is bounded independently of \(j\). The signed reductions earn a maximum pair cut with no marked sites. It is balanced in \(B\), and each pendant triangle is nonmonochromatic.

Fix that pair-only cut, and orient its \(M\) monochromatic rows to give its two global orientations losses \(\lfloor M/2\rfloor,\lceil M/2\rceil\). A perfect word can be planted simultaneously. A fair trial plant is monochromatic on an expected \(M/4\) of these rows, so some plant forces polarities on at most \(\lfloor M/2\rfloor\) of them. The remaining polarities can fill both prescribed totals, and each other row can be oriented to pass the plant. Both canonical pair orientations now miss the strict cutoff. The earlier exact fallback needs a bag of size \(b\), beyond every fixed logarithmic cap for large \(j\).

For \(b=31,63\) the new solver returned 6 failures among 181 clauses and 38 among 821. At \(b=63\) the old solver reported its width limit at 63. After shuffling and switching both physical prints, four full words passed and their actual loss was checked on 44,088 printed rows in total. The pure degree-three squared norms on a separately fixed matching were 138 and 628. An additional 63-site example uses common polarities constant on orbits of multiplication by a primitive element of \(\mathbb F_{64}\). Its unary score has magnitude exactly one on every balanced core word. The two original cuts lost 76 and 79 among 810 clauses, and a cubic choice lost 66. This last test measures the contribution of the cubic terms.

A 511-site planted block tests the proved large-block regime directly. It has 57,568 original clauses, 28,777 used variables, and threshold parameter 16. The displayed balanced cut and its complement lose 5,397 and 5,398 clauses, with 5,397 the first rejected integer. The tested pairing isolated 42,856 actual cubic coefficients. Recovering its orientations by conditional square expectation gave 1,454 failures after completing all pendant sites. The checker also scores the perfect plant.

The other controls include 1,155 complete matchings, 1,536 four-orientation assignments with seven marked sites, 3,300 exact counting inequalities and all eight forbidden corners on one repeated scope. In a 212-row example, 23 repeated-pair leaves alone pay the required 17 in (1). All 256 tested four-word sets there had a passer, with at most 19 failures. These are literal finite controls for the argument above. [Reproducible checker](../experiments/check_cubic_witnesses_in_unbounded_signed_cut_cliques.py)
