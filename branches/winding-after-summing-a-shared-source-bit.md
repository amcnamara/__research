# Winding after summing a shared source bit

A matching of adjacent signed source triples can give an exact expected-polynomial sampler for the complete cold five-row law even when **every original triple fails** its winding test. On a split square torus this works on both original source promises. Any polynomial mixture of winding tables on the original scopes has exponential reverse second moment on the same inputs. The change in the sampled variables is one named bit per matched edge. The sampler sums it before the winding draw and restores it from its exact two-point conditional.

## The four-bit test

For a nonnegative four-bit table \(G\), fix the positions where two inputs agree and let \(S\) be the set where they differ. Identify \(x\) with \(x\oplus S\) and write \(p_{[x]}=G(x)G(x\oplus S)\). Test the following ten rows of four products each.

- For \(|S|=3\), use the four complementary pairs at each of the eight one-bit pins.
- For \(|S|=4\), take the four even complementary pairs in one row and the four odd pairs in another.

**Criterion.** \(G\) is windable if and only if \(2\max_j p_j\le\sum_jp_j\) on every row. These rows include all its ternary pins. Every further pin has free arity at most two.

To prove this, start from a decomposition of \(G(x)G(y)\) into nonnegative terms indexed by partitions of \(S\) into pairs and singletons. Each term must be invariant under flipping any of its blocks in both words. Merge pairs of singletons in a fixed order, adding their old terms to the coarser partition. The required flip invariances persist. At three differences we may therefore take one pair and one singleton. At four differences we may take two pairs. For a fixed such partition its orbit contains exactly two complementary classes. At arity three any two of the four classes are joined by an allowed flip. At arity four both classes have the same parity, and all six edges within each parity sector are available. The converse assigns each edge's mass to its orbit and partition. With at most two differences the single block \(S\) suffices, with the empty partition at equality. [McQuillan, Definition 2](https://arxiv.org/pdf/1301.2880)

The resulting linear problem asks for nonnegative weights on the six edges of \(K_4\) with specified vertex degrees \(p_j\). Necessity follows by summing the other three degrees. For sufficiency place successive intervals of lengths \(p_j\) on a circle of circumference \(\sum p_j\). Rotation by half the circumference pairs no interval with itself in positive length. Its overlap lengths give symmetric edge weights and the prescribed degrees. The zero row uses zero weights. The checker also solves the original degree equations by enumerating all twelve nonsingular four-column bases of the incidence matrix.

## Exact native contraction and its limits

Both printers have \(t=2^{-256}\). Let \(H_j\) be their respective exact private sum at \(j\) true literals. On a triple with corner multiplicities \(a_c\) the factor is \(F(x)=\prod_c H_{|x\oplus c|}^{a_c}\). A pair sharing only \(z\) contributes
\[
               G(a,b,c,d)=\sum_{z=0}^1 L(a,b,z)R(z,c,d).
\]
Retain both summands for the conditional draw. Multiplying a boundary bit by any positive unary multiplies all products in each of the ten rows by the same scalar. A pin on \(z\) gives a product of two binary tables, which passes. [Source reduction, anchor and pad factors](sat-loss-at-five-row-private-junctions.md)

Fix \(L\) to the three clauses forbidding the words of weight one. Vary \(R\) over **all 255** nonempty subsets of the eight distinct corners. In each printer and each internal sign frame, exactly 53 contracted tables pass. Of these, 28 have a nonzero conditional two-bit determinant for every one of the six external coordinate pairs at some pin of the remaining bits. All 116 partners failing the original ternary test also fail after gluing, as do 86 of the 139 individually admissible partners. External sign changes and port relabelings permute the tests.

These are finite integer certificates. Set \(h_j=H_j\) divided by a common positive rational such that the four \(h_j\) are primitive integers. For each corner mask compute \(R_x=\prod_{c\text{ selected}}h_{|x\oplus c|}\), form the sixteen sums of two products, and run the ten four-equation linear programs. Of 10,200 rows, 6,120 admit an explicit degree decomposition and 4,080 have a strict separating inequality. On every gluing with a failing partner, some violated row has
\[
        (2\max p_j-\textstyle\sum p_j)/(\textstyle\sum_x G(x))^2 \ \ge\ 2^{-262}.
\]
On normalized tables this quadratic deficit is 1-Lipschitz in total variation. Its gradient has positive components at the distinguished pair, negative components at its three competitors and zeros elsewhere. The oscillation is at most the combined mass of two distinct atoms. The bound thus gives a positive exterior distance for every tested failing partner. [Exact LP enumeration and normalization](../experiments/check_paired_winding_at_native_junctions.py)

### A field on the internal bit can repair two failing triples

At both ends take the same three forbidden corners. The resulting symmetric ternary weights \(f_j\) at Hamming weight \(j\) are \(H_1^3,H_0H_2^2,H_1^2H_3,H_2^3\). They obey \(f_0f_3>3f_1f_2\) in both printers. A complete group of four source clauses forbidding all corners with the wrong value of \(z\) contributes \(H_1H_2^2H_3\) at the preferred bit and \(H_0H_1^2H_2\) at the other. Write \(\rho=H_0H_1/(H_2H_3)<1\) for these odds. Any number of such groups leaves the strict original ternary violation intact.

Write \(P\) for the product of the two preferred slices and \(Q\) for the product of the other slices. The effective table is proportional to \(P+\eta Q\). At matched internal signs and with zero preferred, the numbers of failed rows at net group counts \(d=0,1,2,3,4\) are \(4,9,9,1,0\), respectively, where \(\eta=\rho^d\). With opposite internal signs they are \(9,5,2,0,0\). Thus the improvement can be nonmonotone before the last failure. At both \(d=4\) and \(22\) each of the six external coordinate pairs actually interacts.

**Uniform bound.** For either preferred value and either internal sign frame, every \(0\le\eta\le\rho^4\) passes strictly in both printers. For each of the four choices of distinguished product in each row, expand the sum of the other three minus that product as \(c_0+c_1\eta+c_2\eta^2\). With \(A/B=\rho^4\), the three Bernstein coefficients on this interval have signs given by
\[
             c_0,\qquad 2Bc_0+Ac_1,\qquad B^2c_0+ABc_1+A^2c_2 .
\]
All 960 integers are positive in the exhaustive certificate. The Bernstein basis is nonnegative and sums to one. This checks the full interval including arbitrarily strong fields.

More generally a sufficiently biased internal bit repairs **any two positive ternary tables**. In every row of the product \(P(a,b,c,d)=L(a,b,0)R(0,c,d)\), the products occur in equal pairs. The smallest slack for any distinguished product is at least \(2p^2\), with \(p=\min P>0\). Put \(K=\max_x\max(P(x),Q(x))\). Replacing \(P\) by \(P+\eta Q\) increases each product by at most \((2\eta+\eta^2)K^2\), while all three competing products increase weakly. Thus \(0\le\eta\le p^2/(2K^2)\) suffices. The actual four-group bound above uses the physical native numbers.

## Finding the matching and drawing all named bits

Let every source bit occur on at most two distinct scopes. Evaluate all original triples under any supplied source pins. Make a graph whose vertices are the scopes. Join two that share exactly one bit when their exact contraction passes the appropriate arity test. Give each edge the number of individually failing endpoints as its weight. A maximum-weight matching covers all failures whenever any admissible disjoint pairing can do so, since its total weight counts each covered failure once. The remaining singletons have their original winding tables. A supplied matching can also be checked directly. Pins on ordinary boundary variables are already included in the test. Pins on internal variables fix the corresponding summand.

The exterior factor graph still uses each free bit at most twice. If each original triple has at most \(B_*\) printed source clauses, every one-bit flip ratio of every new table is at most \(t^{-B_*}\) in either direction. Each summand changes in just one original scope, and the same ratio bound holds for their sum. As in the signed ternary sampler, reciprocal unary rescalings preserve coherent weights and all the local winding rows. If the resulting largest absolute log odds in bits is at most \(\lambda\), repairing two prescribed disagreements costs at most \(2^{2\lambda}\). Thus \(Z_2/Z_0\le\binom n2 2^{2\lambda}\) on \(n\) remaining exterior bits. The rounded winding chain, its pointwise finite-grid correction and sequential pinned counting apply without an arity-dependent step. They give an exact expected-polynomial draw and a randomized relative partition estimate for bounded \(B_*\), or whenever the measured \(2^\lambda\) is polynomial in the printed size. The rare correction uses \(2^n\operatorname{poly}(s)\) work with probability \(2^{-n-4}\). [Mixing theorem](https://arxiv.org/pdf/1301.2880) · [Exact correction and bit budgets](winding-sampling-for-signed-five-row-source-triples.md)

Conditional on the exterior, the matched bits are independent. At each pair draw \(z\) with probability \(L_zR_z/G\), then restore the anchor, paths, private helpers, retained decorations and closing pads from their exact native conditionals. Each named bit is restored exactly once. The native partition includes the primitive table scales and \(2^{s+1}\) for \(s\) source clauses. The full reverse importance moment of the resulting sampler equals one. [Sampler and automatic pairing](../experiments/paired_winding_at_native_junctions.py)

## Opposite original promises on a growing torus

Split each site of the \(l\)-by-\(l\) square torus into two cubic vertices \(A,B\), joined by the matching bit. Attach the two incoming coordinate edges to \(A\) and the two outgoing edges to \(B\). The result is connected, with \(V=l^2\) matched pairs and \(3V\) source bits. Contracting the matching recovers the original torus. Its rows crossed with its columns form connected row–column unions that pairwise meet. Fewer than \(l\) vertices miss some row and some column. The tree-decomposition subtrees of these unions pairwise meet and hence share a bag, so the width is at least \(l-1\).

At every vertex forbid the three weight-one corners. At \(A\) add thirteen four-clause groups preferring the internal bit zero. At \(B\) add nine groups preferring zero on YES and one on NO. Each occurrence has its own printed path, including repeated source clauses. There are \(s=94V\) source clauses. The all-zero word satisfies every base triple. On YES it has loss zero. On NO either value of a matching bit violates at least nine clauses at its endpoints, and all zero attains \(9V>3s/32\). The native minimum at each source word equals its source loss. The two net fields have \(d=22,4\), so both inputs admit the paired sampler. Each of the \(2V\) original scopes still fails, and every contracted tile has all six external pair interactions. On YES an exact native draw yields a source word below \(3s/32\) with probability greater than \(1-2^{-18s}\). On NO the source verifier rejects every word. [Original verifier and quantitative cold bound](sat-loss-at-five-row-private-junctions.md)

For the original-scope lower bound greedily choose \(k=\lfloor V/5\rfloor\) vertices of the split graph at pairwise distance at least three. A radius-two ball contains at most ten vertices. Condition on all bits outside the corresponding triples. Each marked triple has the original three-corner probability tilted by three neighbor unaries and its net internal field. The conditional law factors across marks. Each neighbor contributes the pair \((f_j,f_{j+1})\), where \(j=0,1,2\) counts its other two bits. Multiply the unary on the internal coordinate by \((1,\rho^d)\). For the resulting unaries \(u_i\) and normalizer \(Z_u=\sum_x f_{|x|}\prod_i u_i(x_i)\), the normalized ternary deficit is exactly
\[
       (f_0 f_3-3f_1f_2)\,\prod_i u_i(0)u_i(1)/Z_u^2 .
\]
The minimum base-two floors over all 27 exterior count triples are \(-1790,-1795\) at \(d=4\) and \(-6430,-6445\) at \(d=22\), in bare and decorated order. Thus every conditional target is at TV distance at least \(\delta=2^{-6445}\) from every windable ternary law.

For one chart using windable tables on the original scopes, its conditional at each mark is windable since its neighbors supply unaries there. The same holds for a windable circuit with every named source bit exposed at a distinct dangling terminal, by closing and pinning terminals. Its conditional affinity with the target is at most \(\sqrt{1-\delta^2}\). Multiplying over marks, then summing over the exterior, gives affinity at most \((1-\delta^2)^{k/2}\). A mixture of \(M\) such charts costs at most a factor \(\sqrt M\) in affinity. Projection and Hölder therefore give
\[
                   C_{\rm full}\ \ge\ (1-2^{-12890})^{-k}/M .
\]
The constant is small and fixed. The bound is exponential in \(V\) for a polynomial menu, with arbitrary native completion. Even \(o(V)\) informed edits cost only the square of a subexponential Hamming-ball volume by the fixed-flip argument. The paired algorithm uses the same signed input and restores its internally summed source spins. [Conditional chart classes, affinity and edit proof](three-forbidden-corners-at-nonplanar-native-junctions.md)

On the \(2\)-by-\(2\) torus the bare native log-partition floors are \(2436,-6844\) on YES and NO. The decorated floors are \(2841,-6459\). The checker scores every one of the 8,192 source words across both promises, checks explicit minimum lifts against 570,768 printed rows on sides 2, 4 and 7, and verifies all 512 internal two-point weights in the small unpinned models. Additional controls compare pinned and unpinned partitions to a second integer contraction, restore ten complete named words, and validate the finite-chain correction on 32 atoms. The side-three automatic match exercises the certified winding schedule beyond the enumeration cutoff. The general source instance can lack an admissible pairing. Resolving the project's conditional objective still requires an argument covering its hard images. [Reproducible checks](../experiments/check_paired_winding_at_native_junctions.py)

    python3 -B experiments/check_paired_winding_at_native_junctions.py
