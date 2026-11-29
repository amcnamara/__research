# Recovering a hidden switch on cubic clause graphs

Let \(G=(V,E)\) be connected, simple and cubic, with \(n\) vertices and \(m=3n/2\) edges. For each \(e=uv\) print a clause on \(x_u,x_v,y_e\), where \(y_e\) is a private source bit. The ordered scopes and arbitrary reference literal signs are public. A hidden switch \(\theta\in\{0,1\}^{n+m}\) reverses each selected variable in every occurrence. One coherent indexed row query returns the three printed sign bits by XOR. It permits a character of any subset of that row.

On every growing-girth sequence, the sharp query fraction for recovering the **entire** switch is
\[
             \alpha_*=\frac{31}{3}-4\sqrt6
                     =0.53537436220062094\ldots .
\]
Above any fixed positive margin, one circuit with a hard \(\lfloor\alpha m\rfloor\) row budget recovers the switch with probability \(1-e^{-\Omega(m)}\) on every signing. Below a fixed negative margin, every such circuit has exponentially small recovery probability on all but an exponentially small fraction of switches. The result includes growing-girth cubic expanders of unbounded treewidth.

For **every** connected simple cubic graph, any fixed \(\alpha>1649/3072\) suffices for the upper conclusion as \(m\) grows. In particular \(\alpha=0.537\) suffices. For either original five-row printer at \(t=2^{-256}\), the recovered switch yields a polynomial-work complete proposal with both pointwise domination factor and full reverse second moment \(1+e^{-\Omega(m)}\), uniformly over all switches and reference signs. The lower bound prices identification of the \(n+m\) switch bits. The optimal cap for sampling the physical target on these graphs remains open. [Whole-row query model](whole-row-queries-on-a-switched-loose-clause-cycle.md) · [Conditional-face sampler on a cycle](translated-private-faces-on-the-loose-clause-cycle.md) · [Signed private-leaf physical law](summing-private-leaves-on-mixed-sign-native-expanders.md)

## The exact finite recovery probability

For a Walsh mask \(z\) on the \(n+m\) source bits, let \(F\subset E\) mark its selected leaves. Every row in \(F\) must be read. Let \(S\) be the selected core vertices incident to no edge in \(F\). If \(\nu(G[S])\) is the maximum cardinality of a matching in the induced graph, the minimum number of rows whose union contains \(z\) is
\[
                     C(z)=|F|+|S|-\nu(G[S]).
\]
A maximum matching covers two vertices with each of its rows. Give each remaining marked vertex any incident row. No two unmatched marked vertices are adjacent, so these extra rows are distinct. Conversely assign each vertex in \(S\) to one selected additional row that covers it. The rows assigned two vertices form a matching. At least \(|S|-\nu(G[S])\) additional rows are needed. This proves both the minimum and a polynomial deterministic way to schedule the queries. [Edmonds' matching algorithm](https://doi.org/10.4153/CJM-1965-045-4)

For a budget \(T\), put \(A_G(T)=\Pr_z(C(z)\le T)\) under independent fair mask bits. The best worst-input probability of reporting the complete switch is exactly \(A_G(T)\). For the upper bound, expand each scalar terminal amplitude of an arbitrary \(T\)-query algorithm in characters of \(\theta\). A row query in the answer-character basis multiplies by a character supported within that row and a known reference phase. Inductively every occurring frequency lies inside the union of at most \(T\) rows. This remains true on fixed unnormalized measurement histories and after arbitrary input-independent transformations. Thus each amplitude uses at most \(2^{n+m}A_G(T)\) normalized Walsh characters. Cauchy–Schwarz bounds its squared value at the assigned output switch by \(A_G(T)\) times its squared counting norm over all switches. Summing the terminal outcomes bounds the mean success by \(A_G(T)\), and hence the guaranteed one. An algorithm that terminates early can pad its unused queries with a zero character.

For attainment, prepare the uniform state over masks with \(C(z)\le T\). A Hadamard-uniform trial, reversible maximum matching and measurement of the eligibility bit prepare it in \(1/A_G(T)\) expected public trials before reading any signs. For each retained mask compute its row bank reversibly. Assign each selected bit to the first incident selected row in a fixed ordering. Address those rows with their assigned three-bit characters, removing the public reference phases and padding to \(T\). Uncompute the bank. The resulting phase on \(z\) is exactly \((-1)^{z\cdot\theta}\). After Hadamards, the probability of the correct \(\theta\) is \(A_G(T)\) on every input. In fact the output error distribution is the squared Walsh transform of the eligible-set indicator with denominator \(2^{n+m}|\{z:C(z)\le T\}|\). This also gives the exact finite success law when the preparation cost grows large. The all-leaf mask needs every row, so error-free identification of every switch at a hard fixed budget requires \(T=m\).

Changing one mask bit changes \(C\) by at most one. Indeed a cover for the smaller mask extends by at most one incident row for the new site. With \(\mu_G={\mathbb E}C/m\), bounded differences on \(5m/3\) independent fair bits give each one-sided tail at distance \(\delta m\) from its mean at most
\[
                      \exp(-6\delta^2m/5).
\]
Thus each graph has a transition centered at \(\mu_G m\) with width at most order \(\sqrt m\) for constant error. Above the mean by a fixed linear amount, the exact mask preparation costs bounded expected trials. A fixed-time circuit can take just one trial and guess a fixed switch if it fails. Its correct probability on every switch is at least \(A_G(T)^2\), retaining the same exponential bound.

## A finite uniform bound for arbitrary cubic cores

One has \({\mathbb E}|F|=m/2\) and \({\mathbb E}|S|=n/16=m/24\). The latter requires a selected vertex and three unselected incident leaf marks. An edge belongs to \(G[S]\) with probability \(1/128\), from its two vertex marks and five distinct incident leaf marks. In particular \(\nu\le |E(G[S])|\) implies \(\mu_G\ge205/384\).

Given any graph \(B\), delete one edge from each pair of edges meeting at a vertex, taking the union of these deletions. This gives \(\nu(B)\ge |E(B)|-\sum_v\binom{\deg_B(v)}2\). For an original wedge with three different vertices, both its edges survive in \(G[S]\) with probability \(1/1024\) when the endpoints are nonadjacent and \(1/512\) when they form a triangle. There are \(3n\) wedges in total and three per triangle of the second kind. In a connected cubic graph other than \(K_4\), triangles form vertex-disjoint single triangles or pairs sharing an edge. Two triangles sharing a vertex must share an edge by degree three. A third triangle meeting that diamond would close it to a \(K_4\) component. Thus there are at most \(n/2\) triangles. The expected count of surviving wedges is at most \(3m/1024\), leaving expected matching size at least \(5m/1024\). It follows that
\[
             \frac{205}{384}\ \le\ \mu_G\ \le\ \frac{1649}{3072}.
\]
For triangle-free cores the upper bound improves to \(823/1536\). For the excluded \(K_4\), the exact mean is also \(823/1536\). In row counts zero through six, its 1,024 masks have histogram \(1,34,221,384,272,96,16\). At a three-row cap the exact return probability is \(5/8\).

## The high-girth constant

On the infinite cubic tree, the marked residual components are almost surely finite. Conditional on a present vertex, any specified outward neighbor survives with probability \(1/8\), for its own mark and two further unforced edges. A particular length-\(r\) outward path survives with conditional probability \(8^{-r}\). There are \(3\cdot2^{r-1}\) such paths from a root. Unconditionally the probability that the root belongs to a residual component reaching this distance is at most \((3/32)4^{-r}\) for \(r\ge1\).

In a residual tree let the directed availability \(a_{u\to v}\) be one if the \(u\)-side admits a maximum matching with \(u\) unmatched after removing \(uv\). It equals one precisely when no other neighbor sends availability to \(u\). Indeed matching \(u\) to an available child gains one over the sum of the child optima, while every unavailable child costs one if forced to serve \(u\). Set the message to zero from an absent endpoint. On a directed half-tree condition that its incoming original edge is unforced. The probability \(x\) of being present and available satisfies
\[
            x=\tfrac18(1-x)^2,\qquad x=5-2\sqrt6 .
\]
The factor \(1/8\) enforces the mark and the two unforced outward edges. Given those edges, the two child messages are independent with probability \(x\). Finiteness of the component gives the usual recursion from its leaves, and the displayed equation has a unique solution in \([0,1]\).

On a finite present tree \(U\), its matching size equals the number of vertices hearing at least one available neighbor minus the number of edges whose two messages are both one. To prove this, root the tree. Its matching optimum is the sum, over vertices, of their gains of one whenever a child is available. Counting parents as well adds a gain precisely when a childless-in-availability vertex hears an available parent, which is exactly a mutually available edge. Assign each vertex its first indicator minus half its incident mutual count. The resulting local scores sum to \(\nu(U)\).

For a uniform root on a finite graph, the mean of \(\nu(C_v)/|C_v|\) with value zero at an absent vertex equals the mean maximum matching size per vertex, with \(C_v\) its residual component. On the invariant infinite-tree marking its expectation equals that of the local matching score. Indeed let each present vertex split its score uniformly among its component. The expected sum received at the root equals the expected sum sent, since a tree automorphism interchanges each ordered root–vertex pair and the marking is invariant. The scores are bounded and the components finite.

The root is present with probability \(1/16\), and conditional on this event at least one neighbor is available with probability \(1-(1-x)^3\). An original edge is unforced with probability \(1/2\), and then the two sides independently send availability with probability \(x\). The matching density per original vertex is consequently \((1-(1-x)^3)/16-3x^2/4\). Subtract it from the forced and residual costs, and use \(n/m=2/3\). The limiting mean cost per row is
\[
   \frac12+\frac{(1-x)^3}{24}+\frac{x^2}2
   =\frac13+2x=\frac{31}{3}-4\sqrt6 .
\]
The estimate is uniform over finite graphs of girth \(g\). Choose \(r\ge1\) with \(2r+3<g\), couple any rooted ball of radius \(r+1\) to its tree copy, and inspect the component of the root inside it. Unless it reaches radius \(r\), the finite and infinite component shares agree. Each share lies in \([0,1/2]\), so \(|\mu_G-\alpha_*|\le4^{-r}/32\) after converting from vertices to rows. Together with bounded differences this proves the two sharp asymptotic recovery claims. Below the threshold, Markov's inequality on the mean success bounds the fraction of switches with success larger than the square root of that exponentially small mean. Morgenstern's even-prime-power construction at \(q=2\) gives a concrete growing-girth cubic expander sequence. [Morgenstern, Theorem 5.13](https://www.cs.ubc.ca/sites/default/files/tr/1991/TR-91-11.pdf) · [General matching limits on locally convergent graphs](https://arxiv.org/abs/1102.0712)

## Complete physical proposal

First generate a full exact word at the **public** reference signs. Summing the private source leaf \(y_e\) gives the two-spin factor \(G_j=H_j+H_{j+1}\), with \(j=0,1,2\) the number of true endpoint literals and \(H_j\) the ordered native sum for a source row with \(j\) true literals. Put \(R=G_0G_2/G_1^2\) and \(\beta=(1-\sqrt R)/(1+\sqrt R)\). The original \(t=2^{-256}\) bare and decorated tables satisfy \(25/49<R<1\), so \(3\beta<1/2\). Reversing occurrence signs only permutes rows or columns of the edge table. The heat-bath update under any three neighbors has total disagreement influence at most \(3\beta\), uniformly in the fields. Indeed toggling a neighbor multiplies the odds by \(R\) or \(R^{-1}\), and the maximum corresponding Bernoulli probability change is \(\beta\). Common-threshold coupling from the past therefore draws the physical core exactly in expected polynomial time on arbitrary-width cubic graphs. Given the core, draw each private source literal true with probability \(H_{j+1}/G_j\). Restore its printed sign, the shared anchor, and all ordered path, helper, pad and decoration names from their native conditional probabilities. [Literal bond, exact common maps and private reconstruction](summing-private-leaves-on-mixed-sign-native-expanders.md#deterministic-counts-and-exact-draws)

Independently recover a switch estimate with the \(T\)-query circuit. XOR that estimate into just the \(n+m\) source sites of the reference draw. Every actual source literal has the same truth value as its reference counterpart when the estimate is correct, and every individual physical row has the same loss under this bijection. Thus the proposal \(Q_\theta\) includes the true **complete** thermal law \(\pi_\theta\) with mixture weight \(A_G(T)\). In particular
\[
      \max_w \frac{\pi_\theta(w)}{Q_\theta(w)}
      \ \le\ \frac1{A_G(T)},\qquad
      \sum_w\frac{\pi_\theta(w)^2}{Q_\theta(w)}
      \ \le\ \frac1{A_G(T)}.
\]
No hidden-sign access occurs during reference sampling or restoration. With the one-trial mask preparation the denominator in both bounds becomes \(A_G(T)^2\). These give actual complete draws from the proposal, including the incorrect-estimate component.

One may also impose a worst-case polynomial bound on public gates above the threshold. For \(L\) past sweeps the probability that an unknown survives is at most \(n(3\beta)^L\). Each of the finitely many rational local thresholds can be compared to \(q\) initial fair bits with unresolved probability at most a constant times \(2^{-q}\). Couple the bounded computation to its exact reference version and use any fixed word on timeout. Taking \(L,q\) sufficiently large constant multiples of \(m\) gives reference total variation at most \(2^{-6500m}\) by a union bound over the polynomially many comparisons. Every complete native word has mass at least \(2^{-6416m}\), since the print has at most \(16m\) bits and \(25m\) rows. The bounded reference therefore dominates \((1-2^{-84m})\pi_0\) pointwise. One trial of the mask circuit then gives complete domination factor at most \([(1-2^{-84m})A_G(T)^2]^{-1}\), with uniform polynomial gate size and the same hard query cap.

## Native and combinatorial checks

The checker independently propagates minima over every row bank to all of its submasks on \(K_4,K_{3,3}\), the triangular prism and the cube. It verifies 1,115,136 minima, 1,624 explicit optimal schedules and all 1,048,576 pairs of K4 signed switches and Walsh masks against the printed three-sign responses. The following are exact means.

| Core | Vertices | Rows | Mean cover fraction |
| --- | ---: | ---: | ---: |
| \(K_4\) | 4 | 6 | \(823/1536\) |
| \(K_{3,3}\) | 6 | 9 | \(8771/16384\) |
| Triangular prism | 6 | 9 | \(8775/16384\) |
| Cube | 8 | 12 | \(421021/786432\) |

The tree identity passed all 548 nonisomorphic trees of maximum degree three and sizes two through thirteen. Direct summation over 8,704 local mark assignments verifies the root and half-tree probabilities at the first recursion step. Dyadic outward iteration of the fixed-point equation encloses the first fifteen decimal places of the threshold. The two explicit \(q=2\) Cayley graphs over fields of 4 and 16 elements have 60 and 4,080 vertices, with actual girths 9 and 15. A total of 256 independent masks on those two graphs exercised the matching schedules. The 60-vertex control also restores and rescores both complete native reference words after a supplied switch.

Forty K4 proposal draws at five hard caps exercise both printers, arbitrary public signs, permuted literal slots and relabelled source sites. Their 40,960 Walsh amplitudes agree with an independent transform. Four additional one-trial runs check both sides of the preparation measurement at its exact rank boundary. Directly summing all switch-error contributions for each drawn full atom uses 5,406,720 literal row scores and verifies the pointwise bound on 3,200 returned named bits in total. The replay uses Python and NetworkX 3.4.2. The project’s conditional complexity implication remains open. [Matching schedule and native proposal](../experiments/whole_switch_queries_on_cubic_clause_graphs.py) · [Exact finite replay](../experiments/check_whole_switch_queries_on_cubic_clause_graphs.py)
