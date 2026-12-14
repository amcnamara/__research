# Finding biased row probabilities from the compact signed clauses

A reference word on the pivots can guide a polynomial-time search for correlations even when its own best completion fails the verifier. Each compact exterior component supplies its actual signed edge vectors. Projecting onto intervals for their means gives a distribution on named bit assignments, followed by a new choice of all pivots. On a growing clique torus this works with either constant reference. Both constant boundaries have exact ordinary loss $`s/10>3s/32`$, and the constructed words have zero loss in the finite tests. On the unchanged compact reduction a uniformly drawn reference has exponentially small probability of permitting the useful intervals. [Sharp mean cutoff and honest feasible law](how-much-critical-row-bias-passes-the-compact-pivot-verifier.md)

## An input-derived distribution for a prescribed reference

Recover the proper 15+15 formula with one contact per component at each pivot. For row $e=(p,a,b)$ put $`v_e=\mathop{\mathrm{sgn}}\nolimits(a)\mathop{\mathrm{sgn}}\nolimits(b)X_{|a|}X_{|b|}`$. Enumerating the named spins in one component $C$ gives vectors $v(x)$ whose convex hull $`K_C`$ is its signed cut polytope. Pair each named word with its global complement at equal weight. This keeps every site fair and realizes critical probability $`q_e=(1+\mathbb E v_e)/4`$.

Choose a reference pivot word $z$, for example identically zero. For numbers $`0\lt r\le1`$ and $`\xi>0`$, place each active row, whose pivot literal at $z$ is false, in the target interval $`[-r,-r]`$. For other rows use either $`[r,r]`$ or $`[-r,r]`$. Write $`B_C`$ for the resulting box. If all $`K_C`$ meet $`B_C`$, a deterministic original word has cost at most
```math
                   s\,\big[H_{r/4}+\xi/4\big].
```
Here $`H_{r/4}=H((1-r)/4,(1+r)/4)`$ is the exact price of the two independent fifteen-trial banks. A fixed $`r>4b_*=0.031484402639\ldots`$ permits a sufficiently small fixed $`\xi`$ for strict passage. This sufficiency uses only the signed clauses and $z$. In particular it applies to the *original* compact family on every input meeting the box condition. The relative honest patterns from the preceding theorem prove feasibility of the one-sided boxes at the honest pivot orientation for every $`r\le1`$. The appropriate orientation on every YES remains unknown.

For $`m_C`$ rows in $C$, keep the average $`y_t`$ of $t$ chosen signed cut vectors. At its coordinatewise projection $`b_t`$ onto the box, choose the next vertex minimizing $`\langle y_t-b_t,v(x)\rangle`$. A feasible intersection point implies that the minimum of $`\langle y_t-b_t,v-b_t\rangle`$ is nonpositive, since $`y_t-b_t`$ is an outward normal to the box. A positive value supplies a strict rational separating hyperplane. Otherwise
```math
 (t+1)^2\mathop{\mathrm{dist}}\nolimits(y_{t+1},B_C)^2
   \le \|t(y_t-b_t)+v-b_t\|^2
   \le t^2\mathop{\mathrm{dist}}\nolimits(y_t,B_C)^2+4m_C .
```
Any first vertex has squared distance at most $`4m_C`$. After at most $`\lceil4m_C/\xi^2\rceil`$ vertices the error in each coordinate is at most $`\xi`$ on every feasible instance. Coordinatewise checks permit early termination. An exhaustive linear minimization uses $`2^{n_C-1}`$ vertices and rational dot products. For measured $`n_C=O(\log s)`$ and polynomial $`1/\xi`$ this is polynomial. The compact reduction has $`n_C=O_\eta(\sqrt{\log(s+3)})`$. The code checks its site and optional iteration budgets. The estimate is the squared-distance argument for approaching a convex set applied to these finite received cut vectors. [Blackwell, Pacific Journal of Mathematics 6 (1956)](https://msp.org/pjm/1956/6-1/pjm-v6-n1-p01-p.pdf) · [Exact implementation](../experiments/projecting_component_edge_correlations_into_pivot_boxes.py)

The empirical distribution of the selected vertices, with their fair complements, gives explicit independent component laws. On active rows the excess over $(1-r)/4$ is at most $`\xi/4`$, and on other rows the excess over $(1+r)/4$ is at most $`\xi/4`$. Coupling the Bernoulli parameters at each star increases its expected minimum by at most the sum of positive excesses. Compute the exact conditional prices while fixing the component words, then choose the cheapest pivots for that actual exterior. This proves the word bound. The procedure can also compare its measured initial mean directly to the verifier cutoff.

## Both proposed pivot words can fail

A tile has ten pivot labels, one per edge of $`K_5`$. Give it thirty disjoint $`K_5`$ exterior components. The first fifteen use positive pivot literals and the others negative literals. At each component put two positive exterior literals on the edges of a five-cycle and two negative literals on the other five edges. A component with all its rows active has loss $L$ satisfying
```math
              4L=10+\big[(\textstyle\sum_{i=1}^5 X_i)^2-5\big]/2 .
```
The signed linear term cancels because two edges of each sign meet at each vertex. The minimum is two, so either constant reference loses exactly thirty of three hundred even after optimal exterior completion. A nonconstant pivot word and opposite constant exterior choices on the two component groups give a perfect word.

The edge-correlation box at $r=1/5$ is feasible for *every* prescribed edge signing on $`K_5`$. Decompose its edges into five matchings by deleting a dummy vertex from a one-factorization of $`K_6`$. Choose one matching uniformly, couple the spins on its edges at the requested signs, and use independent fair signs for the different pairs and singletons. Each prescribed signed edge correlation is attained. Attenuating the chosen couplings covers the whole cube. Clique copies joined at a single site can sample their laws independently conditional on its shared fair value. This also proves feasibility after site and pivot gauges.

All four-site resolvent scopes are distinct. A complete opposite pair of components would require the constant-one vector in the cut space of $`K_5`$, which its triangles exclude. Moreover, pair a positive component and a negative component. Where both triples have odd literal parity the combined two component words must cut that edge, since the pivot literals are opposite. A cut of $`K_5`$ has at most six edges. Thus at least four rows in each pair have even parity; fifteen disjoint pairs give at least sixty. Positive components constant, negative components at maximum cuts and a constant pivot word attain sixty. Thus the exact odd-equation loss is $s/5$.

Glue tiles along an even square torus using four edge colors and a separate component slot for each color. Identify just one fixed exterior site at each join. A joined component has nine sites, and an untouched clique in every tile meets all ten pivots. These give a torus minor in the interaction graph. Fixed-boundary minima extend across the single-site joins by complementing an entire minimizing clique if necessary, using the displayed loss identity. The ordinary perfect word and the odd-equation optimum also extend.

All 1,024 boundaries in the base tile were scored after exact exterior completion. There were 872 perfect boundaries and 1,022 passing boundaries. The only two failures were exactly the constant references. Starting the box search from either constant gave normalized expected loss $26.6137047/300$, with a final named loss of zero. Independent native permutations and gauges produced zero on 5,700 and 7,500 actual clauses, and the side-four torus had zero on 4,800 originals. The largest local count in that torus was 205 chosen vertices, including repetitions.

There is a bipartite fixed-reference control as well. Each positive component has ten hubs and a leaf for every ten-bit hub-literal sign pattern. The leaf literals have five of each sign. At any fixed hub word the best leaf decisions lose exactly 1,930 of 10,240 rows, by summing the minority of the two fair five-trial counts over the 1,024 sign columns. Give fifteen such positive components one edge at each common pivot and use private exterior pairs for the negative rows. The fixed reference zero loses $`193s/2048>3s/32`$, while the bounded-shore majority constructor applies to the whole input. [Signed controls and both original encodings](../experiments/check_projected_critical_row_boxes.py)

## The number of usable references on the actual reduction

Assume the unmodified compact estimates $`n_E\le40\eta s,\ |Q(x)|\le32\eta,\ |T(x)/s-1/4|\le18\eta`$ at every named exterior $x$, with $`\eta=2^{-25}`$, $P=s/30$. In these formulas $sQ$ sums the signed exterior products and $T$ counts critical rows. Let $`G_z(x)`$ sum the products on rows inactive at $z$ minus those on active rows. If a fair-site distribution has average signed product at most $`-r+\xi`$ on the active rows, then
```math
            \max_x G_z(x)/s\ \ge\ \mathbb E G_z/s
                      \ \ge\ r-\xi-32\eta .
```
This necessary test allows arbitrary dependence among all exterior bits and checks only an average. For fixed $x$, a uniform independent $z$ makes $`G_z(x)`$ a sum of $P$ independent signed coefficients of magnitudes at most thirty. Changing a fraction $`\alpha`$ of pivot orientations changes the normalized statistic by at most $`2\alpha`$. A Chernoff bound and a sum over the $`2^{n_E}`$ named words give
```math
 \Pr_z(\text{some reference within }\alpha P\text{ meets the active bound})
 \le 2^{n_E}\exp[-P(r-\xi-32\eta-2\alpha)^2/2]
```
when the quantity squared is positive. At $`r-\xi\ge0.031`$ this is at most $`2^{-P/1600}`$ at $`\alpha=0`$ and $`2^{-P/20000}`$ at $`\alpha=0.01`$. This restriction is on the reference used to construct the marginals even when all final pivot bits are free.

There is a test without fair site marginals. Use the difference of the two *critical counts* in place of the signed products. If the active critical rates average at most $1/4-b$, the necessary normalized difference is at least $`b-18\eta`$. At fixed $x$ the sum of squared pivot coefficients is at most $15T(x)$, because $`(A-B)^2\le15(A+B)`$. Therefore the fraction of usable references is at most $`2^{n_E}\exp[-(b-18\eta)^2s/(30(1/4+18\eta))]`$ at $`b>18\eta`$, at most $`2^{-P/3500}`$ already for $b=0.0078$. [Original all-word estimates](choosing-compatible-local-words-on-the-complete-balanced-printer.md#thirty-distinct-right-questions)

A reference chosen *from* one fair named exterior can have a large scalar score on every input. At each pivot orient toward its larger signed bank difference. The expected normalized maximum is $`\binom{30}{15}/4^{15}=0.144464448\ldots`$ for $G$, since the thirty edge products at each pivot are independent fair signs. For the critical-count statistic the expectation is $`1/4-2H_0=0.0621919822\ldots`$. Neither calculation depends on satisfiability. A large scalar score alone does not supply the simultaneous row biases.

For a literal perfect example use one positive-pivot row with two positive exterior literals on each of the 561 edges of $`K_{34}`$, using a different pivot per edge. Give each pivot fourteen additional positive rows with opposite exterior signs and fifteen negative rows with two positive exterior signs, all on private pairs. The all-one named exterior passes and its unique maximizing reference for $G$ is zero at every pivot, with score $14s/15$. The box would demand a correlation at most $`-r+\xi`$ on every clique edge. Every spin vector has clique sum at least $-17$ by squaring its magnetization. Averaging limits $`r-\xi\le1/33`$, below the critical correlation $`4b_*`$. In a chain of these cells identify a private site at each join using different rows at consecutive joins. Alternate cells have disjoint sites. In independent fair exterior draws the all-one event in any of these fixed-size cells has a fixed positive probability. Thus the maximizing reference fails the simultaneous box test somewhere with probability $`1-\exp[-\Omega(k)]`$ on a growing perfect $k$-cell chain. This prices the everywhere row constraint. The verifier can tolerate some failed rows, and using an aggregate allowance in constructing the component laws is a separate question.

The archive checks 60 feasible boxes, five strict rational separators, 65,536 full scalar-reference comparisons and 16,830 rows in the planted scalar obstruction. The input algorithm uses a signed reference and has a verifiable word guarantee when its component boxes fit. Finding directions or a sufficient aggregate substitute on every original compact YES remains open.
