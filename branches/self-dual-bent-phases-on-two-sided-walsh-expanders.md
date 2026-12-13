# Self-dual bent phases on two-sided Walsh expanders

The frustrated Walsh signing of the five-row junction admits exact expected-polynomial full native samples and deterministic relative partition counts on simple connected six-regular bases with nonconstant adjacency spectrum in \([-9/2,9/2]\). This is the source NO signing with minimum \(3s/32\), at the original \(t=2^{-256}\), for both native decorations. The sampler accepts the microscopic clause list with shuffled names, arbitrary literal order, and independent bit gauges. A uniform proposal covers configurations outside every strict majority phase by a pointwise bound. Two distinct symmetry classes of majority phases receive their computed partition weights. [Literal source and promise](which-source-cuts-fit-the-nine-bit-junction-budget.md) · [Bipartite port calculation and gas sampler](alternating-bent-phases-on-the-bipartite-walsh-expander.md)

## Local states and global phases

Use \(n\) base vertices, \(s=6144n\) proper source clauses, and \(R=H_0H_2^3/(H_1^3 H_3)<2^{-248}\) from the literal native table. In the recovered local coordinates each block has a named 32-bit word with sixteen signed twin sums \(x_i\in\{-1,0,1\}\), half the sum of the two signed spins at coordinate \(i\). Let \(B_{ij}=(-1)^{i\cdot j}\) for \(i,j\in\mathbb F_2^4\). With \(b=x^\top B y\) at an edge, summing its two original ports gives a factor proportional to \(R^{256-|b|}(1+R^{|b|})^2\). The ratio to the optimal edge factor is
\[
                \rho(h)=R^{64-h}\left(\frac{1+R^h}{1+R^{64}}\right)^2,
                \qquad h=|b|.
\]
The shared port proof gives \(h=64\) exactly for saturated bent states \(x=f,\ y=\pm Bf/4\). Every other edge has \(h\le60\) and \(\rho(h)\le4R^4<2^{-990}\). Each projective saturated vector represents two named words related by global complement within that vertex. Partial twin sums retain their original raw multiplicities below.

Exact enumeration of the \(2^{15}\) projective sign vectors gives 448 bent types. Walsh duality \(f\mapsto Bf/4\), taken modulo global sign, is an involution on them. It has 20 fixed types, ten at each sign of the eigenvalue \(4\) or \(-4\). On a connected nonbipartite graph a globally optimal word must use one of these types at every site. Propagating an optimal type across an odd closed walk applies duality an odd number of times. Each of the 20 constant projective phases has \(2^n\) raw orientations of equal port-summed weight. All are included.

## A pointwise correction for every remaining core word

Say a word belongs to a phase when strictly more than \(n/2\) sites have its self-dual projective type. Distinct phases cannot both be majorities. Call an edge bad if its magnitude is below 64. A word outside all strict majority phases has **at least \(3n/8\) bad edges**.

Group the bent sites by their orbits under the dual involution, and put all nonbent sites in a further class. Edges between classes are bad. If all classes have size at most \(n/2\), the upper spectral bound gives \(|\partial S|\ge(6-9/2)(1-|S|/n)|S|\ge3|S|/4\) for each class. Summing counts each crossing twice and yields \(3n/8\). If the nonbent class has a majority, every incident edge is bad and the asserted bound follows.

It remains to price a majority set \(S\) carrying a pair of distinct dual types. Give their sites values \(+1,-1\), respectively, and give the exterior value zero. If \(e\) counts edges of equal nonzero signs and \(b_0=|\partial S|\), the quadratic form of \(6I+A_G\) gives
\[
           4e+b_0=\sum_{uv\in E}(x_u+x_v)^2\ge(6-9/2)|S|.
\]
All \(e+b_0\) edges are bad. The complement of \(S\) has size at most half, so \(b_0\ge3(n-|S|)/4\). Hence \(e+b_0\ge3|S|/8+9(n-|S|)/16\ge3n/8\). This use of the lower spectral bound controls alternation even when a single dual orbit occupies all vertices.

For a named raw core word \(w\), normalize the port-summed weight by the mass of one perfectly aligned projective phase,
\[
                  W(w)=2^{-n}\prod_{uv}\rho(|b_{uv}|).
\]
On the remaining words the ratio to uniform core probability \(2^{-32n}\) is strictly below \(2^{31n}(4R^4)^{3n/8}<2^{-340n}\). Give the extra proposal branch weight \(D_0=2^{-340n}\). After drawing a uniform 32-bit word at each vertex, reject any self-dual majority and otherwise accept with the computable probability
\[
                     2^{371n}\prod_{uv}\rho(|b_{uv}|).
\]
This bound controls every individual word, including raw twins of zero sum.

## Correcting the majority phases

For a fixed self-dual phase \(f\), use the connected components of the set of vertices whose raw word is outside its two preferred orientations. A polymer has size at most \(n/2\). Its activity sums the product of the incident edge ratios over all such raw labels in the component, with a factor \(2^{-|C|}\). Exterior sites use either orientation of \(f\); the absolute edge factor is unchanged. Nonadjacent components factor exactly. Every edge from \(C\) to a preferred site is bad, since the preferred type has a unique optimal mate. For each labeled component as well as after summing the labels with their proposal multiplicity, the envelope is
\[
                  w_f(C)\le 2^{31|C|}(4R^4)^{3|C|/4}<2^{-700|C|}.
\]
More precisely \(2^{31|C|}\) times any single product of edge factors also satisfies this bound. This licenses the signed-label thinning used by the perfect polymer-gas sampler. Let \(\Xi_f\) be its unnormalized partition. Supports of size at least \(n/2\) contribute at most \(2^n 2^{-350n}=2^{-349n}\) to each \(\Xi_f\) by summing over vertex subsets. Every strict-majority word is present, since its entire defect support has size less than half.

Select a phase with weight \(\Xi_f\), or the uniform branch with weight \(D_0\). Given a phase draw its gas, reject a total defect support of size at least half, and otherwise draw the component labels and the independent orientations at remaining vertices. Given the uniform branch use the pointwise acceptance above. On either branch the accepted contribution of a named word is exactly \(W(w)\) divided by \(\sum_f\Xi_f+D_0\). The mean success probability exceeds \(1/2\) because each \(\Xi_f\ge1\) and its rejected mass is at most \(2^{-349n}\). The positive, random activity test and the conditional label step are the same as in the bipartite sampler. An accepted component is seen with probability at most \(w_f(C)\); its expected cost for conditional label rejection is proportional to \(2^{-700|C|}/w_f(C)\). Their product is summable over rooted supports on the degree-six host.

At each vertex the operations
\[
              f(i)\longmapsto (-1)^{a\cdot P i} f(Pi+a),
           \qquad P^\top P=I,\quad a\in\mathbb F_2^4
\]
permute twins and flip their raw signs. Applying the same operation everywhere preserves \(|x^\top B y|\). The bilinear sign acquires only the common multiplier \((-1)^{a\cdot a}\). Enumeration of the 48 ordered orthonormal bases and 16 shifts partitions the 20 fixed projective types into orbits of 12 and 8. The corresponding \(\Xi_f\)'s agree within each orbit. The algorithm selects the two orbits with weights \(12\Xi_1,8\Xi_2\), together with \(D_0\), and selects a uniform phase within the chosen orbit. It calculates separate brackets for \(\Xi_1,\Xi_2\).

To price *exact* selection with this alphabet, use the verified insertion-ratio recursion at degree six. For budget \(b\) include rooted supports of size \(k\le b\), consult child ratios at budget \(b-k\), and round each term down at \(96+72b\) fractional bits. An envelope \(r=2^{-150}\) suffices for
\[
              |\widehat g_b-g|\le2^{-90-64b}.
\]
Indeed there are at most \(36^{k-1}\) rooted \(k\)-sets and at most \(7k\) child queries each. At zero budget \(g-1\le r/(1-36r)<2^{-90}\). For positive \(b\), the omitted tail is bounded by \(r(36r)^b/(1-36r)\). Rounding costs at most \(2^{6b}2^{-96-72b}\). Products of inverse ratios on \([1,\infty)\) are Lipschitz in the sum of coordinate differences. The propagated coefficient in units of the claimed bound is at most \(\sum_{k\ge1}7k36^{k-1}(r2^{64})^k<1/16\). These three errors fit the displayed bound.

A \(k\)-set activity can be evaluated by streaming \(2^{32k}\) raw labels. The rational edge factors have common denominators of polynomial bit length because their exponents are bounded by constants times the number of incident edges. Thus one truncated query costs at most \(2^{42b}\operatorname{poly}(n,b)\): the local enumeration uses at most \(36^{k-1}2^{32k}\) evaluations at size \(k\), and the child recursion has coefficient \(\sum_{k\ge1}7k36^{k-1}2^{-42k}<1/4\). The singleton activity has the shorter binomial sum over the number of raw flips from either orientation. Telescoping \(n\) ratios gives the partition brackets. At binary precision \(j\) use \(b=\max(0,\lceil(j+\lceil\log_2(n+1)\rceil+4-90)/64\rceil)\). Comparing a uniform binary prefix with the three cumulative probability intervals costs another digit with probability \(O(2^{-j})\). Since \(42/64<1\), the expected bit work is polynomial in the input. This prices the relative phase normalization even for a nontransitive phase family. [Insertion recursion](exact-chart-choice-from-small-insertion-ratios.md) · [Exact selection implementation](../experiments/bounded_activity_chart_choice.py)

Write \(A=H_1^3H_3\). The full native partition equals \(2^{s+1+n}A^{s/4}[R^{192}(1+R^{64})^2]^{3n}\) times \(\sum_w W(w)\). The latter differs from \(\sum_f\Xi_f\) by at most \(20\cdot2^{-349n}+2^{-340n}\). Subtract the possible excess from the lower bracket (keeping 20 as a lower bound) and add the residual to the upper bracket. For relative tolerance \(\epsilon\) use gas accuracy \(O(\epsilon/n)\) per insertion. If the absolute correction exceeds \(\epsilon/8\), then \(n=O(\log(1/\epsilon))\) and exact enumeration over \(2^{32n}\) raw core words is polynomial in \(1/\epsilon\). A truncated ratio therefore gives a deterministic relative count on all input sizes. Sampling the two ports conditionally, then all native path differences, helpers, decorations, closing pads and the common anchor completes the exact full draw. [Full driver and count](../experiments/self_dual_phases_on_two_sided_walsh_expanders.py)

The same simple-host estimate used for the bipartite counts applies here. Every nonempty capped set of size \(k\) has at least six boundary edges, by \(k(7-k)\) for \(k\le6\) and the rounded bound \(3k/4\) for \(k\ge7\). Interpolating these two lower bounds on the boundary gives \(w_f(C)\le 2^{-5197-61k}\). Summing rooted sets gives \(\sum_C w_f(C)\le n2^{-5257}\). Thus \(\Xi_f\le \exp(n2^{-5257})\). This gives a direct \(1+2^{-2048}\) enclosure on the eight-site native inputs below.

## Recovering the phases from the literal names

The microscopic decoder reconstructs a signed list of proper source triples and certifies equality by reprinting the signed clause multiset. The port slices recover the base vertices, the signed pairs of twins, and one signed \(16\)-by-\(16\) matrix per oriented edge. Missing lower-order cancellations or inconsistent twin pairings are rejected. The two spectral promises can be checked by exact positive-semidefinite elimination on \(9nI-2nA_G+12\mathbf1\mathbf1^\top\) and \(9I+2A_G\). The same integer checks apply at odd orders. [Native reprinting decoder](sampling-the-rank-one-walsh-junctions.md#recovering-the-source-from-the-microscopic-clause-list) · [Port slices](../experiments/sampling_the_bipartite_hadamard_source.py)

Choose a root frame from a single dephased edge, and transport it along a breadth-first tree using the fact that a Walsh column is a distinct character up to sign. Relative to promised canonical frames, the root frame is a signed permutation \(D\) for which \(B D B/16\) is also a signed permutation up to sign. Indeed its transported incident endpoint is a frame, so the edge identity \(D^\top B D'= \pm B\) gives \(D'=\pm B D B/16\). Repeated transport alternates these two relative transformations up to the free edge signs. An odd cycle supplies an edge between vertices at the same depth parity. In provisional coordinates its matrix is therefore \(M=\pm E^\top B E\) with *one* common signed permutation \(E\).

Recover a common frame for \(M\) by forming \(M_{ij}M_{i0}M_{0j}M_{00}\). Its entries are the characters \((-1)^{(p_i+p_0)\cdot(p_j+p_0)}\) for some ordering of the sixteen points. Enumeration finds four mutually orthogonal vectors of self-pairing one. Their four character signs label all sixteen translated points, and \(M_{i0}\) gives the needed row signs. Apply this signed permutation at one endpoint of the odd edge and restart transport there. The resulting common relative transformation \(E'\) obeys \(E'^\top B E'=\pm B\), so its Walsh dual is \(\pm E'\). All edge transports therefore close in this frame. The driver certifies the result against every entry of every remaining edge, retains the two signed port names, and returns samples on the microscopic input names. [Implementation](../experiments/self_dual_phases_on_two_sided_walsh_expanders.py)

## An exact comparison of the two marked phase weights

Consider a defect at a vertex where precisely one raw twin bit is flipped from one of the two preferred orientations. If \(a\) is its Walsh coordinate, the compressed value at \(a\) is zero. Its edge to an intact phase has magnitude 60. Let \(Bf=4\sigma f\) and \(L_{ab}=\sigma f_a f_b B_{ab}\). For defects punctured at \(a,b\) the edge magnitude is \(56+L_{ab}\), by expanding the bilinear form after deleting the two coordinates.

Take the induced graph of two triangles joined by one bridge. On the printed fourteen-vertex base the six vertices have seven internal edges and 22 exterior edges. They occupy less than half the base. At fixed coordinates there are four raw words per punctured vertex, from two orientations and two twin choices. The normalized activity of this marked event in the \(f\) chart is exactly
```math
       2^6\,\rho(60)^{22}\rho(57)^7 P_f\bigl(\rho(55)/\rho(57)\bigr),
       \qquad P_f(z)=\sum_{a_1,\ldots,a_6=0}^{15} z^{\,\#\{ij:L_{a_i a_j}=-1\}}.
```
For the 12- and 8-member classes the coefficients in ascending order are respectively

| Class size | Constant | \(z\) | \(z^2\) | \(z^3\) | \(z^4\) | \(z^5\) | \(z^6\) | \(z^7\) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 12 | 615168 | 2629888 | 4748544 | 4714240 | 2823424 | 1017600 | 209664 | 18688 |
| 8 | 614912 | 2631680 | 4743168 | 4723200 | 2814464 | 1022976 | 207872 | 18944 |

One can compute each polynomial by fixing the bridge coordinates and multiplying the two triangle polynomials. Their difference is \(256(1-z)^7\). Since \(0<R<1\), \(\rho(57)>\rho(55)\), so this gives a strictly positive difference in the marked weights. Total partition weights sum over all markings and other defect configurations. The two full partition weights are enclosed separately by the sampler. [Fixture, enumeration and finite checks](../experiments/check_self_dual_phases_on_two_sided_walsh_expanders.py)

## A missing phase costs exponential full second moment

Fix any one self-dual type \(f\) and let \(E_f\) be the event that every vertex has that projective type. Its unnormalized mass is exactly one after the \(2^{-n}\) orientation normalization. All correct-majority contributions are bounded by the chart partitions, giving
\[
       \pi(E_f)\ \ge\ \bigl(20\exp(n2^{-5257})+2^{-340n}\bigr)^{-1}.
\]
Consider any sampler which selects among the capped gases of other phases and uniform independent raw cores, with arbitrary mixture weights and arbitrary completion of the ports and microscopic variables. The gas of any other phase assigns zero mass to \(E_f\), since its defect set there would be the entire connected graph. The uniform law assigns \(2^{-31n}\). The same argument allows arbitrary strict-majority proposals for other phases. Cauchy–Schwarz on \(E_f\) gives full native relative second moment at least
\[
       \frac{2^{31n}}{(20\exp(n2^{-5257})+2^{-340n})^2}\ \ge\ \frac{2^{30n}}{441}.
\]
This covers menus that keep just one representative of each orbit and sample words only around those representatives. The exact sampler restores every member of a selected orbit.

## Reproduction

Run the self-dual checker with Python and NetworkX. It independently tests all 20 phase labels, all 5,120 punctured pairings, the two 16,777,216-assignment marked sums, 128 signed odd-return congruences, and all 20,864 cuts of four concrete bases. It compares 720 finite insertion ratios and 72 exact chart decisions with directly summed gases of unequal weights. On eight independently renamed source lists it compares 1,474,560 literal row scores, including a seven-site base. The two shuffled microscopic lists on the eight-site base have 933,888 and 1,228,800 clauses. The exact draws fill 491,825 and 639,281 named variables and attain the native and source loss 4,608 in both finite runs. The theorem samples the full positive-temperature law, including words above that minimum. The project’s conditional complexity implication remains open. [Reproducible checker](../experiments/check_self_dual_phases_on_two_sided_walsh_expanders.py)
