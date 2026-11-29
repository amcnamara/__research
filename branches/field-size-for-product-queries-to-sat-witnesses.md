# The field size needed to detect SAT witnesses with product weights

For a formula \(F\) on \(n\) named bits, define its field score at unary weights \(u_i=(a_i,b_i)\) by
\[
 Z_F(u)=\sum_{x:\,F(x)=1}\prod_{i=1}^n u_i(x_i)
 \quad\text{over }\mathbb F_q,\qquad q=2^r.
\]
The unweighted score is the witness count modulo two. Already one opposite-bit constraint has two witnesses and unweighted score zero. Over the full class of SAT witness sets, polynomially many product-score queries distinguish empty from nonempty with bounded error exactly for field schedules \(q(n)=\Omega(n/\log n)\). This holds for adaptive classical and coherent quantum queries. The lower bound uses a connected, proper 3-CNF with an explicit witness algorithm when the clauses are visible. On its hidden matching the optimal one-query hit has an exact formula.

Returning the whole score on random weights has a further cost. Throughout the polynomial-query field regime, for polynomially bounded, efficiently specified field orders, a uniform quantum polynomial-time scorer correct on two thirds of the random weights for **each** printed formula exists exactly if \(\oplus\mathrm P\subseteq\mathrm{BQP}\). At \(q\ge8n\), predicting only whether the score is nonzero with that accuracy is equivalent to \(\mathrm{SAT}\in\mathrm{BQP}\). Neither uniform algorithm is supplied by an evaluation oracle. Earlier work gave a sufficient field order \(4n\), an exponential lower bound for binary subcube parity queries, and a determinant weight that can couple all sites over the binary field. [Cyclic coefficient probes](cyclic-coefficient-probes.md) · [Determinant sign tests](cyclotomic-sign-density.md)

## Product queries and the upper bound

Scale each nonzero pair to one of the \(K=q+1\) projective points \((1,z)\), \(z\in\mathbb F_q\), and \((0,1)\). Scaling multiplies the score by a known scalar. A zero pair returns zero identically. For the decision to which the query bounds apply, the evaluator is the only access to the witness set. Its query addresses may use arbitrary combinations of named weights, and the reply is the full field scalar. In the coherent version the oracle adds the binary encoding of that scalar to an answer register.

Draw each point independently and uniformly. For every nonempty witness set,
\[
 \Pr[Z_F(u)\ne0]\ \ge\ (1-1/K)^n. \tag{1}
\]
The witness tensor is nonzero since each Boolean word has its own coordinate. Before specializing a site, select a nonzero pair of coefficients of the two slices indexed by the same choices at all other sites. At most one projective point annihilates this pair. Induction proves (1). A unique word attains equality. Thus \(q=\Omega(n/\log n)\) gives inverse-polynomial hit probability and \(q=\Omega(n)\) gives constant hit probability. Independent trials certify YES on a nonzero reply. Repeating the test after ordinary witness-bit restrictions also recovers a named witness with polynomially many exact queries, since a wrong declaration of emptiness on any of the \(O(n)\) restrictions can be suppressed by repetition. A restriction can be imposed by a pinned unary weight, and the field can be held at its original order.

## Exact minimax hit on a hidden matching

Take \(m\) even ordinary variables and a perfect matching \(M\). On each edge require opposite bits. Seven proper clauses fix three named pads to zero. Add the two rows \((x_i\lor x_j\lor h)\) and \((\neg x_i\lor\neg x_j\lor h)\) for each edge, using one fixed-zero pad \(h\). A final pad-only clause accepts the three zeros, or rejects them after a single sign change for the empty control. These connected YES/NO prints have \(n=m+3\) variables and \(m+8\) rows with identical named scopes for each \(M\). Their YES score is
\[
 \left(\prod_{\text{pads }h}a_h\right)
 \prod_{\{i,j\}\in M}(a_i b_j+b_i a_j).
\]
The factor on an edge is its binary-characteristic determinant. A hit requires every edge to join different projective points. The pads can be kept at unit zero-bit weight. From the actual rows, setting opposing pins on the endpoints gives a witness and a nonzero score in linear time. [Actual printers and scores](../experiments/product_witness_field_queries.py)

For a color histogram \(c=(c_1,\ldots,c_K)\), let \(s(c)\) be the fraction of all \((m-1)!!\) matchings with different colors on each edge. Its maximum is attained at the balanced histogram \(c^*\) with counts \(\lfloor m/K\rfloor,\lceil m/K\rceil\). To see this, pool any two colors of counts \(a,b\), retaining all outside labels, then uniformly redistribute the \(a\) labels among their \(a+b\) positions. Against a fixed matching already proper outside the pool, let \(j\) edges be wholly inside the pool. All matching edges leaving it have differently colored endpoints. The conditional hit probability is
\[
 \frac{2^j(a)_j(b)_j}{(a+b)_{2j}},
\]
where the falling factorial is zero when fewer than \(j\) positions are available. For fixed \(a+b\) each factor \((a-i)(b-i)\) increases on moving one label from the larger count to the smaller until they differ by at most one, whenever the original probability is positive. If the original probability is zero, the move cannot lower it. Average over the uniform matching and repeat. This proves the claim.

A fixed coloring has hit probability at most \(s_*:=s(c^*)\) on a uniform matching. Conversely permuting the balanced coloring uniformly gives probability \(s_*\) for **each** fixed matching. This proves one-query minimax optimality among all correlated randomized choices of activities. An exact expression, with \((-1)!!=1\), is
\[
 s(c)=\sum_{j=0}^{m/2}(-1)^j\frac{(m-2j-1)!!}{(m-1)!!}
 [z^j]\prod_{i=1}^{K}\left(\sum_{h=0}^{\lfloor c_i/2\rfloor}
 \binom{c_i}{2h}(2h-1)!!z^h\right). \tag{2}
\]
This is inclusion-exclusion over disjoint same-color edges. The bracket counts choices of the forbidden edges and the double factorial completes them. The coefficients have polynomial bit length and unoccupied colors may be omitted. For \(m=8\), \(s_*=12/35\) over \(\mathbb F_2\) and \(68/105\) over \(\mathbb F_4\).

For \(K\le m\) the bounds
\[
 (1-1/K)^{m/2}\ \le\ s_*\ \le\
 \min\!\left(1,e^2\sqrt{m/K}\,(1-1/K)^{m/2}\right) \tag{3}
\]
give the exponential rate also when \(K\) grows. The lower bound uses independent uniform colors. For the upper bound expose a uniformly random pair of remaining vertices. With \(v>K\) vertices its conditional probability of being same-colored is at least \((v-K)/(K(v-1))\), by the sum of squared color counts. Bound the survival probability by multiplying \((1-1/K)v/(v-1)\) for \(v=m,m-2,\ldots>K\). At most \(K/2\) powers of \(1-1/K\) are missing. Their inverse product is at most \(\exp[K/(2(K-1))]\). The sum of \(1/(v-1)\) in these steps is at most \(1+\frac12\log(m/K)\) by the decreasing integral bound, giving (3) since \(K\ge3\). If \(K\ge m\), distinct colors give \(s_*=1\).

A classical procedure making \(T\) adaptive evaluations has an all-zero transcript on the empty control. For any fixed internal randomness, each of the \(T\) addresses on that transcript hits at most fraction \(s_*\) of all matchings. The transcript distributions on the empty control and the uniformly mixed YES differ in total variation by at most \(Ts_*\). Thus the bounded-error cost on the matching promise is \(\Theta(1/s_*)\) by independent balanced trials. This reasoning also charges sums of explicitly listed product tests by the total number of terms. The binary determinant weight is a different representation with its own score-computation problem.

The coherent cost on the same promise is \(\Theta(1/\sqrt{s_*})\). In the computation with the zero oracle, write \(p_t(M)\) for the squared norm on addresses where matching \(M\) has a nonzero reply before query \(t\). Then \(\mathbb E_M p_t(M)\le s_*\), including superpositions of arbitrary scalar multiples of the canonical weights. Telescoping the two computations changes the final state norm by at most \(2\sum_t\sqrt{p_t(M)}\). Averaging over \(M\) gives \(2T\sqrt{s_*}\). It must be at least \(1/3\) for bounded-error distinction. For the upper bound prepare the uniform permutation of the balanced colors, compute a phase conditioned on a nonzero scalar and apply amplitude amplification. Every matching has the same known good weight \(s_*\). For \(s_*\ge1/4\) use direct trials. For smaller \(s_*\), choose the nearest Grover iteration to the first maximum of \(\sin^2((2j+1)\arcsin\sqrt{s_*})\), then verify. The restriction to evaluation access applies on both sides. In particular coherent access changes the query exponent on this family and leaves the field-order threshold unchanged. [Bennett, Bernstein, Brassard and Vazirani, SIAM J. Computing (1997)](https://arxiv.org/abs/quant-ph/9701001)

Together (1) and (3) give the threshold in the opening paragraph. For the lower bound at arbitrary lengths, use the largest even \(m\le n-3\) and fix any leftover bit to zero by a proper unit with two pads. If \(q(n)\) fails the stated growth bound, along a subsequence \(m/(K\log n)\) is unbounded. The upper bound on \(s_*\) then beats every inverse polynomial on that subsequence. Bounded-query, constant-confidence detection requires and admits \(q(n)=\Omega(n)\). The comparison between the two field orders is quantitative. At \(q\sim b m/\log m\), for \(b>0\), classical query cost on the matching family is \(m^{1/(2b)+o(1)}\) and coherent query cost is \(m^{1/(4b)+o(1)}\), using natural logarithms.

## The cost of returning a random exact score

For each proper 3-CNF on \(N\) variables, suppose an algorithm takes the formula and the **specified** canonical projective activities as input. With independent uniform activities and fresh internal randomness it returns the exact scalar with probability at least \(2/3\), averaged over both. Assume a polynomially bounded, uniformly computable power-of-two field schedule and a polynomial-time field representation. A scalar computation of this kind suffices to recover the parity of the witness count of an arbitrary proper 3-CNF on \(n\) bits with bounded error whenever one can choose polynomial padding \(N\ge n+3\) with
\[
 q(N)\ge256(n+1),\qquad q(N)^2\ge256N. \tag{4}
\]
These conditions hold at all sufficiently large lengths after polynomial padding for every \(q(N)=\Omega(N/\log N)\), and even for \(q(N)=\Omega(N^{1/2+\epsilon})\) with fixed \(\epsilon>0\). For example \(N=(n+3)^2\) works eventually throughout the polynomial-query regime. Finite starting lengths can be handled by direct enumeration.

Add \(d=N-n-3\) bits on a path and three fixed-zero pads. Each edge forbids adjacent ones by a binary clause padded by a fixed zero. A tautologically satisfied proper clause \(x_i\lor\neg h_1\lor h_2\) at each core or path bit connects every variable to the pads. Thus the enlarged connected formula has a product score \(Z_F(u)D(v)\), where \(D\) is known for every supplied tuple \(v\) of padding weights. Its path part has two terminal sums for the last bit, updated from \((A,B)=(1,0)\) by
\[
 (A,B)\longmapsto \big(a(A+B),bA\big).
\]
At the end take \(A+B\) and multiply the three zero-pad activities. If \(A\ne0\) and \(A+B\ne0\), the next pair is nonzero and projectively uniform. If \(A=B\ne0\), the next pair is zero with probability \(1/K\) and otherwise has first coordinate zero. If \(A=0\ne B\), the same probability gives a zero pair and every survival gives direction \((1,0)\). Consequently the unconditional probabilities of the live states \(A=B\ne0\) and \(A=0\ne B\) at each time are at most \(1/K\) and \(2/K\), respectively. A step kills the pair with probability at most \(3/K^2\). Including terminal cancellation and the three pads gives
\[
 \Pr[D(v)=0]\le 3d/K^2+4/K. \tag{5}
\]
For \(d=65{,}536\) and \(q=4{,}096\) this certifies survival above \(0.987\). Fixing that many padding bits all to zero would give survival below \(1/8{,}000{,}000\).

For the core write \(P(z)=Z_F((1,z_i)_i)\). It has total degree at most \(n\), and \(P(\boldsymbol1)\) is the desired parity. Choose independent uniform field vectors \(a,b\) and evaluate on the random curve \(z(t)=\boldsymbol1+ta+t^2b\). For distinct nonzero \(s,t\), the two core vectors are independent uniform affine vectors since the \(2\times2\) coefficient determinant is \(st(t+s)\ne0\). At each parameter draw fresh projective padding activities and fresh scorer randomness. Conditional on no core point being at infinity, uniform projective activities have exactly this affine core marginal. The conditioning event has probability at least \(1-n/K\). Assign any value at a zero denominator and otherwise divide the returned score by \(D\). Equations (4) and (5) give per-symbol error at most
\[
 \frac{1}{3(1-n/K)}+\frac{3d}{K^2}+\frac4K <\frac38.
\]
Errors at distinct parameters are pairwise independent. This includes randomized or quantum scorers started afresh on each classical input.

Use \(L=64(n+1)\) distinct nonzero parameters. The true word is the evaluation of a univariate polynomial of degree at most \(2n\). Unique decoding corrects \(\lfloor(L-2n-1)/2\rfloor\ge31L/64\) wrong symbols. The error count has variance at most \(L/4\) and mean at most \(3L/8\). Chebyshev bounds the decoding failure by \(1024/(49L)<1/3\) for \(n\ge1\). To decode, find a nonzero pair \(Q,E\) with \(Q(t_i)=E(t_i)y_i\), \(\deg E\le e\) and \(\deg Q\le2n+e\), where \(e\) is the correction radius. A locator for the wrong symbols supplies a solution within that radius. For any nonzero solution \(E\) cannot vanish identically, and \(Q-E(P\circ z)\) vanishes at more points than its degree. Polynomial division and evaluation at zero return \(P(\boldsymbol1)\). This is the classical polynomial self-correction method applied after preserving the padded scorer distribution. [Gemmell and Sudan, *Information Processing Letters* (1992)](https://doi.org/10.1016/0020-0190(92)90195-2)

Conversely each binary coordinate of a prescribed field score is an \(\oplus\mathrm P\) predicate. Guess a word, check the formula, multiply its unary activities, and accept that path if the chosen coordinate is one. A bounded-error quantum algorithm for \(\oplus\mathrm P\) recovers every coordinate at the supplied weights by amplification, hence also the random whole score. Parity of proper 3-CNF witnesses is \(\oplus\mathrm P\)-complete by the parsimonious circuit encoding of a polynomial-time verifier with named nondeterministic choices, fixed zero pads and uniquely determined gate outputs. Equation (4) and the decoding reduction therefore give the stated equivalence. The same proof applies to classical randomized polynomial time with \(\mathrm{BPP}\) in place of \(\mathrm{BQP}\). The proof uses exact scalar agreement on the indicated average. An estimator for a density, or an instrument emitting its own correlated activities, has a different interface.

For just the nonzero flag at \(q\ge8n\), every YES has flag one with probability at least \(7/8\) by (1). NO always has flag zero. A \(2/3\)-correct average predictor outputs one with probability at least \(13/24\) on YES and at most \(1/3\) on NO, so independent trials decide SAT. Conversely an amplified SAT decision predicts the flag at the required accuracy by returning the decision. This locates the remaining computational requirement for that flag. Establishing the existence of the uniform quantum predictor would give \(\mathrm{SAT}\in\mathrm{BQP}\) and, under the external premise \(\mathrm P=\mathrm{BQP}\), \(\mathrm P=\mathrm{NP}\). A field-size or oracle-query bound alone leaves that existence open.

## Smaller fields on named clauses

On connected proper 3-CNFs of maximum occurrence eight, a ternary NAE path extends the preceding average-score parity reduction to fields above a sufficiently large multiple of $N^{1/3}$. Disjoint clauses give a uniform zero predictor below a small multiple of the same scale. At unrestricted degree the subsequent graded-packing proof gives the same cube-root upper power. [Unrestricted support theorem](the-cube-root-field-threshold-at-unrestricted-clause-occurrence.md) [Proof and actual path weights](typical-zero-scores-and-ternary-path-padding-for-three-cnf.md)

## Reproducible checks

The checker enumerates 842,597 matching/histogram comparisons, 39,975 projective scores on all nonempty small witness sets, 266 microscopic product scores from the two proper prints with 224,896 named clause/word entries, and 235,200 amplitude entries from four Grover rotations on all 105 eight-site matchings. It checks 12,380 path scores against literal independent sets, 90 bounded-distance corrections and 1,344 paired curve evaluations. Three complete reductions over \(\mathbb F_{1024}\) recovered the parity from the actual printed formulas with 762 noisy score calls in total. The large-size claims follow from the displayed inequalities. [Score and reduction code](../experiments/product_witness_field_queries.py) · [Finite controls](../experiments/check_product_witness_field_queries.py)
