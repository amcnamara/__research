# Independent-site repair of the mixed clause Gram

A deterministic polynomial-time constructor passes the strict old \(3s/32\) verifier on a coupled dense class of signed proper ternary sources. Its common feasible Gram has orthogonal exterior directions, up to disjoint signed identifications which protect every paired NAE triangle. In each repaired star the other two variables of all its clauses use distinct exterior directions. If every unmatched row meets one such pivot of degree at most **29**, the word passes at arbitrary reuse of those directions in other stars. The algorithm also checks the exact price for nonuniform degrees, sign counts and rows outside the repaired stars.

The degree boundary for **one independent-set repair of a random draw** is sharp on a connected family. At degree 30, even an input- and word-dependent choice of the entire independent set passes with probability at most \(\exp[-\Omega(r)]\) on the sources below. Here the two exterior shores have \(32r\) sites each, the printed size is \(O(r^2)\), and the Gram is the true covariance of an explicit distribution on perfect words. The deterministic constructor can select a rare orientation. On both direct five-row printers its output has exactly its computed old loss. These are results on a restricted input class and a specified rounding operation. The general mixed-Gram witness problem and the conditional complexity objective remain open. [Mixed feasibility and density cutoff](uncanceled-cubic-mass-at-the-original-signed-clause-verifier.md) · [Previous matched core](matching-the-unpaired-rows-after-cubic-cancellation.md)

## Actual gains at the published covariance obstruction

On an ordinary word define \(G_v\) as the number of false rows meeting \(v\) minus the number whose unique true literal is at \(v\). It is exactly the decrease in original loss when \(v\) flips. For an independent set \(I\) in the primal graph, flipping its positive-gain sites saves exactly \(\sum_{v\in I}(G_v)_+\), since no row is charged twice.

In the published complete tripartite covariance blocks, the attainable Gram gives identical projections within each part after undoing site switches. Every internally failing block has one failed row per triple, and flipping every site of any one part repairs all its internal failures. There are at most two bridge endpoints in a block. Choose a part avoiding both. Add the fresh pad of every failed bridge. This gives **one simultaneous independent repair to a perfect word on every coherent draw**, even when all bridges initially fail. On the signed input, remove bridge clauses marked by their single private site, recover the tripartitions as components of the primal complement within each connected block, and maximize the measured gain over the bridge-free parts. This reads no hidden plant. Coherence is a property of the specified attainable covariance. [Original covariance obstruction](gaussian-rounding-of-an-exact-perfect-word-covariance.md)

## A Gram and a price computed from the rows

Use the established exact pairing of opposite cubic signs. There are \(r_3\) signed NAE triangles (including the common reference where a binary OR was obtained) and \(D=s-2r_3\) unpaired ORs. For every signed opposition on a pair of names count the triangles it protects. Give that unordered edge its larger count and corresponding parity. Compute a maximum-weight matching. Each triangle can contain at most one matched edge. If the weight is \(r_3\), a simultaneous family of disjoint oppositions protects every triangle. Give each matched pair one orthogonal unit direction with those prescribed relative signs and give every other name its own direction. Check on every unpaired row that its three names and the reference have different directions. The three-vector sum bound is attained at \(-1\), and every four-vector cross sum is zero. This is an exact common feasible mixed Gram obtained without solving for a perfect word. The parent feasibility solver also starts at the identity and returns orthogonal directions on purely unpaired inputs. Its density gate is a separate test before that solve.

Decode relative to the reference. The other direction bits are independent and exactly fair, so no numerical Gaussian integration is needed. Choose unmatched old sites which avoid all paired triangles. Require independence of the pivots and require the \(2d_v\) exterior directions in the star of each chosen \(v\) to be different. The implementation checks these conditions while greedily adding sites in increasing degree order up to a chosen limit. Across different stars there is no independence requirement and shared exterior pairs are allowed.

A row is critical at its pivot when its two other literals are false. Given its critical positive and negative counts \(A,B\), the best pivot bit costs exactly \(\min(A,B)\). Within its star the critical indicators are independent Bernoulli variables of parameter \(1/4\). With \(a,b\) the two signed occurrence counts and \(U\) the number of unpaired rows having no chosen pivot, the exact repaired mean is
\[
       U/8+\sum_v H(a_v,b_v),\qquad
       H(a,b)=4^{-a-b}\sum_{i,j}\min(i,j){a\choose i}{b\choose j}3^{a+b-i-j}.
\]
This prices actual old rows. A nonpositive gain needs no flip. At fixed exterior direction bits the critical probabilities in each star belong to \(\{0,1/4,1/2,1\}\) and remain independent. Multiply the corresponding linear Bernoulli generating factors and use \(\mathbb E\min(A,B)=\sum_{k\ge1}\Pr(A\ge k)\Pr(B\ge k)\). Untouched rows have the product price for their unfixed literals. Fix each exterior direction to the cheaper conditional side, then choose every pivot's majority demand. All tables have polynomial size and rational bit length, also at unbounded degree. The original full signed word is scored before microscopic completion. [Constructor and charge](../experiments/independent_repairs_of_mixed_clause_grams.py)

Enumeration of every integer split \(a+b\le29\) gives
\[
 \max_{1\le a+b\le29}\frac{H(a,b)}{a+b}
 =\frac{194769825489094721}{2089670227099910144}
 =0.09320601067\ldots <3/32 .
\]
At degree 30 the balanced split gives \(\mu_{30}=27065987806868645/288230376151711744=0.09390400889\ldots\). These are exact binomial sums. The checker also compares an independent tail calculation at all 945 splits through degree 42.

## A dense mixed source with no matching savings

Let \(K\) have size \(d\) in the 32-element binary vector space. Choose an invertible binary linear map \(L\) for which \(I+L\) is invertible. The checker uses multiplication by \(X\) modulo \(X^5+X^2+1\) and verifies both permutations. Use \(r\) group labels on each of two shores. For every \(i,j,x,k\), \(k\in K\), put
\[
  y=k+Lx,\quad z=x+y,\qquad
             (A_{i,x}, B_{j,y}, C_{ij,z}).
\]
All scopes are distinct. Each \(C\) meets \(d\) disjoint \(A,B\) pairs and each exterior site meets \(dr\) distinct pairs of other names. For each allowed \(x,y\) the induced \(A\)-\(B\) graph contains \(K_{r,r}\). At \(d\ge17\) any two \(x\)'s in a pair of groups share a permitted \(y\), so the source is connected. It has \(D=32r^2d\) unpaired rows.

To obtain a mixed source, introduce \(Z_{i,x}\) and print opposite NAE corners on \(A_{i,x},-Z_{i,x},B_{j,y}\) over \(p\) fixed allowed slots \(k\) whenever \(i=j\bmod m\), with \(m\mid r\). The common matched direction \(Z=A\) protects every paired row. If \(pr/m\ge3\), every covering matching uses all these \(A,Z\) pairs. Omitting one such pair could cover at most two of its distinct triangles with the other two sides. All \(C\)'s stay available for repair and all exterior stars satisfy the distinct-direction check. The pure and mixed sources have unbounded width and exterior degree. Arbitrary signs on the unpaired rows satisfy the same upper bound. For \(d=29,\ p=2,\ m=1\), the unmatched fraction is \(29/33\) and the certified repaired fraction is at most \(0.093207\cdot29/33<0.082\). The unmodified fair draw on these unpaired rows has mean \(D/8>3s/32\).

The earlier alternating-component matching keeps every unpaired row. Every free component containing a primary has at least \(d\) distinct incident rows. Each row meets at most three components. For \(d\ge4\), after deletion of any one row this incidence graph still satisfies Hall on the component shore. Thus every row can be exposed by a maximum matching. In these dense examples each incidence piece has deficiency at least \((1-3/d)\) times its number of rows, so deletion by the alternative deficiency bound gives no savings either. The prior charge is \(r_3p_3+D/8\), already too large on the displayed mixed family. This comparison holds on the original connected source, before any rounding.

## A true perfect-word covariance which defeats every independent-set choice at 30

Let \(r\) be even and \(d=30\). Let \(h(k)\) take value one at fifteen slots. Give a row its sign bits (one means negative)
\[
        \big((i+j\bmod2)\mathbin\oplus h(k),\
              i+j\bmod2,\ h(k)\big).
\]
Every forbidden corner has even parity. At every site on each of the three shores there are exactly as many positive as negative unpaired occurrences. Independent fair bits \(\alpha_i,\beta_j\) and a uniformly random binary linear functional \(\ell\) on the five-dimensional space give perfect old assignments
\[
 A_{i,x}=\alpha_i+\ell(x),\quad
 B_{j,y}=\beta_j+\ell(y),\quad
 C_{ij,z}=1+\alpha_i+\beta_j+\ell(z).
\]
All three bits on a row have odd joint parity. Distinct primary sites use distinct nonzero linear forms and hence are pairwise independent and individually fair. Set \(Z=A\) wherever present. Adding the independent homogeneous reference gives exactly the Gram used above. The same perfect-word construction works with fourteen or fifteen positive slots at \(d=29\), permitting direct comparison on both sides of the boundary.

Now start from the Gram's independently fair **primary** signs. On the \(D\) unpaired rows let \(Y=V-\sum_v(G_v)_+\). Every word obtained by changing any independent set has unpaired loss at least \(Y\). The \(C\)'s alone reduce the expected unpaired loss to \(\mu_{30}D\). At an exterior site the signed demand difference is a difference of two independent \(\operatorname{Bin}(dr/2,1/4)\) counts. Its sign is multiplied by an independent fair root sign. Its expected positive gain is at most \(\sqrt{3dr}/8\), by its variance. There are \(64r\) exterior sites, giving
\[
 \mathbb EY\ \ge\ \mu_{30}D-8r\sqrt{90r}.
\]
A change of one old bit changes \(V\) by at most its unpaired degree \(t\), and row contributions to the sum of positive gains by at most \(6t\). Thus \(Y\) has coordinate differences at most \(7t\) and the sum of their squares is \(49\cdot32d^2r^2(2r+1)\). For \(p=0\), or \(p=1,\ m=64\) in the mixed source, the constant
\[
 \Delta=\mu_{30}-\tfrac3{32}(1+2p/(30m))
\]
is positive. In the latter case it equals \(81212724873017/1441151880758558720\). Extra paired failures only increase loss. Whenever \(a=\Delta D-8r\sqrt{90r}>0\), the bounded-differences bound on **any** adaptive independent repair is
\[
  \Pr[V_{\rm after}<3s/32]\le
  \exp\!\left[-\frac{2a^2}{49\cdot32d^2r^2(2r+1)}\right]
  =\exp[-\Omega(r)] .
\]
The bound also prices polynomial menus by a union bound. If, conditional on a public reference, primary draws are independent with absolute spin bias at most \(\beta\), coupling to fair bits costs at most \(21\beta D/2\) in the mean lower bound. The same exponential conclusion holds when \(21\beta/2<\Delta\). These estimates apply to draws from the stated Gram. A deterministic choice from its sign support can use the actual signed input to return a perfect word.

## Two whole shores can still be insufficient

On a larger-degree connected control, use three copies of a binary group of size \(q=2^k\), and print all four even forbidden corners on every \((A_x,B_y,C_{x+y})\). There are \(s=4q^2\) rows, all unpaired. The same perfect-word distribution with one label bit per shore gives the identity Gram on primaries. The conflict graph is complete tripartite. With \(F=(-1)^A,\ G=(-1)^B,\ H=-(-1)^C\), the loss is \(q^2(1-T)/2\), where
\[
        T=\mathbb E_{x,y}F(x)G(y)H(x+y)=\sum_\chi\widehat F(\chi)\widehat G(\chi)\widehat H(\chi).
\]
The strict verifier requires \(T>1/4\). With any one shore fixed, the maximum of \(T\) over both others is exactly the largest absolute normalized Fourier coefficient on that shore. Parseval bounds the sum, and suitable signed copies of a maximizing character attain it. Thus even two arbitrary complete-shore rewrites chosen adaptively after the fair draw pass with probability at most \(6q\exp(-q/32)\). More generally, if any one initial shore changes at most \(\gamma q\) sites, its correlations move by at most \(2\gamma\), giving \(6q\exp[-q(1/4-2\gamma)^2/2]\) for \(\gamma<1/8\). The original four corners expose their binary parity, so Gaussian elimination is a positive perfect-word control on these signings. This obstruction concerns repairs that preserve too much of a random draw.

## Pricing independent improvements for other feasible Grams

For any proposed independent set and a general common finite-coordinate Gram draw, its **best** local repair mean has a deterministic additive approximation at unbounded degree. At a pivot of degree \(d\), sample \(k\) incident rows independently with replacement. Each sampled row casts a vote \(+1,-1\) or zero according to its signed critical demand after the exterior is drawn. Choose the sampled majority. If the true normalized demand difference is \(h\), a wrong sign costs \(d|h|\), at most \(d|\hat h-h|\) on that event. Given the exterior, the mean excess is at most \(d/\sqrt{k}\) by the variance of the sample mean. Distinct pivots cover disjoint rows. Hence the sampled price lies between the exact repaired mean and that mean plus \(s/\sqrt{k}\).

Expand its expectation over the \(k\) sampled rows and one scored row at each pivot. Every term sees at most \(2(k+1)\) exterior literals and the reference. With polynomially bounded integer Gram coordinates, coordinate alphabet, numeric range and dimension as in the published finite rule, dynamic programming over these dot-product sums prices every term exactly. The same recurrence works after any prefix of normal coordinates. For fixed \(k\) this is polynomial in the full input, with an exponent depending on \(k\). Conditional expectation chooses a normal vector whose subsequent exact independent repair costs at most the initial sampled price. Thus any fixed positive margin of the **specified** independent repair on this finite law can be certified at a sufficiently large fixed \(k\). Choosing a suitable feasible Gram or independent set on every hard input is an additional obligation. [Finite sampled-majority evaluator](../experiments/pricing_sampled_majority_after_mixed_rounding.py)

The signed checker replays 80 original covariance repairs including all bridges, 8,192 exact star continuations, 296,960 literal scores on perfect-word samples, and 194,304 microscopic rows through both complete renamed printers. It prices 2,880 adaptive one-site changes, 720 finite-coordinate histogram continuations and all 4,096 two-shore choices in the miniature Fourier control. [Full checker and generators](../experiments/check_independent_repairs_of_mixed_clause_grams.py)
