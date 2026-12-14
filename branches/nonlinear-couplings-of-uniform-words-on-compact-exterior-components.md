# Nonlinear couplings of uniform words on compact exterior components

There is a connected, perfectly satisfiable 15+15 family on which a polynomial-time algorithm learns a nonlinear coupling of two uniform three-bit words and returns a strictly passing microscopic word. Independent draws from **every matching of uniform affine component laws** have exponentially small strict-passage probability on the fixed-degree family. All thirty signed critical-row probabilities at every pivot are exactly $1/4$ under both proposals. One discrepant corner is unavoidable even for the optimal nonlinear transport. On two shuffled native inputs the learned rule returned zero failures among 153,900 and 202,500 rows.

In a sequence with growing degree the sharp limiting fraction of designated pairs requiring a nonlinear law for mean passage is $`0.5136994545\ldots`$. On the separate square-free compact SAT cover a quantitative obstruction permits a growing number of components per random or entangled source. The original all-YES word remains open. [Earlier affine component couplings](one-coupled-row-pair-in-a-single-named-exterior-word.md) · [Crossed site pairs](descending-two-site-phases-through-crossed-pivot-rows.md) · [Compact cover](whole-component-pivot-laws-on-a-linear-cover-of-the-compact-verifier.md)

## A signed assignment problem on complete words

Write $s=30P$ for the ordinary clause count. Recover the degree-thirty pivots, their signed banks and the connected components of the exterior graph. Require thirty distinct components at each pivot. Given the exterior word, the optimal pivot loses $`\min(A,B)`$ rows, where $A,B$ count rows with both exterior literals false on the positive and negative sides. Independent uniform component words give independent $`\mathop{\mathrm{Bernoulli}}\nolimits(1/4)`$ demands at each pivot. Their normalized expected cost and the opposite-bank coefficient are
```math
 H_0=\frac{27065987806868645}{288230376151711744},\qquad
 c=\frac{1564232384641751}{4323455642275676160}.
```
The target is strictly below $3/32$. Either microscopic printer admits a literal decoder and completion attaining each ordinary word's exact loss. [Baseline and conditional cost](four-site-exterior-relations-at-thirty-pivot-occurrences.md) · [Pointwise completion theorem](lean-pointwise-loss-for-both-five-row-printers.md)

Consider a possible pair $C,D$ of exterior components. Keep the complete marginal on each uniform. At a common pivot $p$ let $`J_p`$ be the probability that both signed exterior corners are critical. If all other contacts there are independent of these two and each other, the change in the **unnormalized** pivot cost is $`k_p(J_p-1/16)`$. For opposite banks, $`k_p=\Pr[X=Y]=480c`$ for independent $`X,Y\sim\mathop{\mathrm{Bin}}\nolimits(14,1/4)`$. For equal banks,
```math
 k_p=-\Pr[V=U+1],\qquad U\sim\mathop{\mathrm{Bin}}\nolimits(13,1/4),\quad V\sim\mathop{\mathrm{Bin}}\nolimits(15,1/4)
```
independently. In the opposite-bank case the mixed difference of the minimum at fixed remaining counts is $`1_{\{X=Y\}}`$. In the equal-bank case it is $`-1_{\{V=U+1\}}`$. The one-row marginals cancel from the difference of expectations.

Build a cost matrix on the full word alphabets of $C,D$ by adding $`k_p`$ to each cell meeting both critical corners at $p$. Minimize its expectation over uniform marginal couplings. Duplicate the smaller alphabet equally to the larger size $N$, a power of two. Every original coupling lifts to a doubly stochastic matrix after normalization and splitting the duplicate masses. Such a matrix is a convex combination of permutation matrices. Indeed its positive support has a perfect matching by Hall, and subtracting the least entry on that matching and iterating gives the decomposition. Thus an integer maximum-weight matching on the two copies gives an exact optimizer. Its $N$ equal atoms specify a shared classical sampler. Two independently operated component measurements on one fixed entangled resource with this same single-word interface also produce a feasible classical joint table. [Kuhn, The Hungarian method for the assignment problem, 1955](https://doi.org/10.1002/nav.3800020109)

Let the menu of possible component edges satisfy the following observable condition. Among edges with **both** endpoints at any one pivot, every two intersect. Every matching of the menu then has at most one double contact per pivot. Its gain is the sum of its optimal edge gains, because independent paired resources with a single contact retain that row's marginal. A maximum-weight matching therefore gives the exact best mean in the menu, over all uniform component transports. The implementation considers components with at most $`\lfloor\log_2(s+1)\rfloor`$ sites. It takes edges with at least two common contacts in decreasing order of multiplicity, admitting each when it preserves the condition. Its cost and two matching problems have polynomial input size, integer weights of $`O(\log s)`$ bits after clearing denominators, and polynomial running time. On an arbitrary conflicting menu the optimum statement applies to the admitted edges. [Edmonds, Maximum matching and a polyhedron with 0,1-vertices, 1965](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p125_A1b.pdf)

Fix each chosen pair to its cheapest conditional atom, then each remaining exterior site to its cheaper conditional bit. At an unresolved double contact use its exact joint probability. The other contacts have critical probabilities in quarters. Convolving the two banks and applying the same two-indicator mixed difference gives the exact conditional minimum expectation. One choice always costs at most the current mean. The returned named bits and the optimal pivot values receive a literal rescore. On a malformed print recognition can return failure. On any admitted source with certified mean strictly below the cutoff the resulting word passes deterministically. Derandomization can also return good words at higher means. A lower bound on fresh draws addresses the sampling guarantee. [Implementations for both printers](../experiments/coupling_uniform_words_on_exterior_components.py)

## A nonlinear three-bit table with dispersed incompatible rows

Use the three-bit words numbered $`0,\ldots,7`$. A row fixes the two bits that make its exterior literals false, so its critical set is an edge of the three-cube. Put
```math
 f=(0,1,6,2,5,7,3,4).
```
Take all 75 ordered cube-edge pairs $(S,T)$ with $`f(S)\cap T=\varnothing`$. Add $`(\{0,1\},\{1,3\})`$. For each of the 76 pairs use one positive row with critical set $S$ in component $A$ and one negative row with critical set $T$ in $B$. Let $`D_{xy}`$ count the resulting simultaneous corners. In numerical word order it is
```math
 \begin{pmatrix}
 0&4&5&9&4&5&6&7\\3&1&5&5&8&5&7&6\\5&7&2&5&5&9&0&5\\[0pt]
 4&6&0&5&5&7&3&8\\6&4&7&5&5&0&8&3\\7&5&9&5&5&2&5&0\\[0pt]
 8&5&5&0&4&5&5&4\\5&8&5&4&0&5&4&5
 \end{pmatrix}.
```
The sum $`\sum_xD_{x,f(x)}=1`$ achieves the sum of the row minima uniquely. Thus even the best complete uniform coupling has positive total coincidence. Over affine bijections this minimum is 18, attained three times. An exact finite certificate iterates the eight translations and the ordered triples of distinct nonzero columns $(u,v,w)$ with $`w\ne u\oplus v`$, and sums the eight indicated entries. The checker also enumerates all 40,320 permutations and all 2,619 affine cosets in six bits with full projections.

The affine lower holds for the convex hull of uniform affine laws with full marginals. For an affine relation, remove its offset. The two projections identify the quotients by the two side kernels. These kernels have equal dimension. Lift a quotient basis on each side, identify the kernels by an isomorphism and extend to a linear bijection of the two full cubes whose graph lies in the relation. Translating that graph by the vertical kernel partitions the relation into affine bijective graphs. This argument includes affine functions of common uniform latent bits with arbitrary extra independent affine noise.

## One received family and its verifier threshold

Take a prime $`q>m`$, where $m$ is a positive multiple of 135 and $`q>30`$. Use pivots $(i,j)$ for $`i\in\mathbb F_q,\ 0\le j\lt m`$. Column $i$ has two three-site components $`A_i,B_i`$. At the first 76 positions modulo 135 place the corresponding marked row on each of them. Fill the other 28 slots using 28 distinct slopes $`r=1,\ldots,28`$. Slot $r$ uses the two-site component $(r,i+rj)$. At the other 59 positions the two extra slots use slopes 29 and 30. Give each pivot fifteen rows of each sign. Every star meets thirty distinct components. The $j=0,1$ active stars connect successive columns via slope one and $`A_i`$, and every other star reaches a $j=0$ star via slope one. The signed scope repetitions in this constructive family are allowed. The separate hard cover below is pair-linear.

At zero on $`A_i,B_i`$, both marks are never simultaneously critical, including the added type. Choose the pivot to pay its single request, when present. Choose filler signs so the zero filler word satisfies every row whose pivot literal is false. This proves perfect feasibility. The distributional bounds permit any filler signs. On each full column, the exterior site degrees in $`A_i,B_i`$ exceed 30 and the filler degrees are $m$ or $59m/135$, so the pivots are recognized at degree thirty. Distinct slopes meet at most once, as do a column and a slope. Only $`A_i,B_i`$ have repeated common contacts. The algorithm recovers exactly these candidate edges even after site renaming, local gauges and row shuffling.

Write $z$ for the coincidence sum of an eight-atom bijection on the 76 types. Its expected cost per ordinary row over a period, with the unmarked components independent, is
```math
 H_0-\frac{76-2z}{135}c.
```
The learned transport gives $`\mu_N=0.0937056881205496\ldots`$ at $z=1$. The best affine table gives $`\mu_A=0.0937968084778273\ldots`$ at $z=18$. An unmatched designated pair has the independent cost, which is at least its affine optimum.

Allow a proposal to choose **any matching** of exterior components and any uniform joint law within each pair. All pairs and unpaired components are independent. An undesignated paired edge hits at most one pivot twice. At fixed other counts its absolute change over independent indicators is at most $3/16$, since $`0\le J_p\le1/4`$ and the mixed difference has magnitude at most one. Split these extra pairs successively. At each step the other groups at the pivot are independent of the current pair. There are at most $16q$ matched edges since there are $32q$ components. The entire improvement from these choices is at most $3q$ raw units, or $1/(10m)$ per row.

Let at most $`\lfloor\rho q\rfloor`$ designated pairs use a law outside the convex hull of affine laws. The infimum mean over the whole matching class lies within $1/(10m)$ below
```math
  \mu_A-\frac{34c}{135}\frac{\lfloor\rho q\rfloor}{q}.
```
The displayed value itself is attained by the best affine and nonlinear maps on the indicated columns. As $`q,m\to\infty`$, the strict sides of the transition meet at
```math
 \rho_*=\frac{135(H_0-3/32)/c-40}{34}
        =\frac{27320540971809685}{53183901077819534}.
```
Fresh draws below any fixed subcritical fraction pass with probability $`\exp[-\Omega(q)]`$. Above a fixed supercritical fraction the attaining construction passes with probability $`1-\exp[-\Omega(q)]`$. A group change affects at most $2m$ rows, and the sum of row influences over groups is $s$. Independent bounded differences gives a one-sided tail at gap $`\epsilon s`$ of at most $`\exp(-\epsilon^2s/m)`$. For the pure affine comparison one may keep $m=4320$ fixed, giving bounded degree and $`\exp[-\Omega(s)]`$. At that size either conclusion about the mean survives arbitrary sign changes on $`s/50{,}000`$ rows preserving balance. This follows from the literal one-unit Lipschitz bound per changed row, the unchanged menu and the preceding two strict margins.

## How many intact components can share a resource on the compact SAT cover?

Use the actual spread compact reduction, on which any two whole components share at most one pivot. Its $S$ ordinary rows have $`n_E\le(40\eta+o(1))S`$ exterior sites, maximum constant site degree $`\Delta`$, component size $`M=O(\sqrt{\log S})`$, and exterior girth $`g=\Omega(\log\log S)`$. The published spread construction chooses a fixed $`\eta<2^{-25}`$. Put $`T=2^{\lfloor(g-1)/2\rfloor}`$. All components smaller than $T$ together have at most $`2n_E`$ edges. Otherwise one such component has a subgraph of minimum degree three, whose tree neighborhood gives at least $1+3(T-1)$ distinct sites. The same argument and the bulk density ensure $`T\le M`$ on large nontrivial inputs. Arbitrary completions of these small components are allowed. [Original compact density and small-component count](choosing-compatible-local-words-on-the-complete-balanced-printer.md) · [Square removal and charged attachment](whole-component-pivot-laws-on-a-linear-cover-of-the-compact-verifier.md)

Each large component now emits a single named word from its own local operations on independent shared resources. The resources can be classical random variables or independent multipartite quantum states with arbitrary dimensions, local measurements and no communication. The received instance is public and fixed. Components with disjoint sets of resources have jointly independent outputs. For the quantum statement this follows by tracing out unused parties and factoring the product of source states over the disjoint reader sets. Denote by $`q_e`$ the probability that the signed exterior pair on large row $e$ is critical. Uniform full words have $`q_e=1/4`$. Write $`R_s`$ for the number of small rows and $`D=\sum_{e\ {\rm large}}(1/4-q_e)_+`$.

At each pivot join two large row contacts when their components read a common source. Give vertex $e$ weight $`q_e(1-q_e)`$, and let $`v_p`$ be its minimum weighted vertex-cover cost. Then the expected optimal loss $L$ of the final word satisfies
```math
                    \mathbb E L\ \ge\ H_0 S-R_s/4-D-\sum_p v_p .
```
To see this, discard the small rows. Successively replace each covered demand by an independent Bernoulli variable with its original mean $q$. Conditional on the other indicators the Boolean finite difference of the minimum is a number $G$ in $`[0,1]`$. The change in expectation has magnitude $`|\mathbb E[(I-q)G]|\le q(1-q)`$, since the positive and negative parts of $I-q$ have the same expectation $q(1-q)$. After all replacements the remaining contacts have disjoint resources. Couple the independent demands monotonically to fair-corner rates $1/4$, paying at most $D$ in the direction needed, and append independent fair-corner demands for the missing small rows, paying at most $`R_s/4`$.

If each large component reads at most $a$ resources and each source reaches at most $B$ large components, let $`k_j`$ count those reached by source $j$. All contacts paid by the unweighted edge bound are at most $`\sum_j\binom{k_j}{2}\le a(B-1)n_E/(2T)`$, by square-freeness and the size of a large component. For $`q_e=1/4`$, the lower mean fraction is therefore
```math
    H_0-\frac{n_E}{S}\left(\frac12+\frac{3a(B-1)}{32T}\right).
```
Even $`a(B-1)\le1024T`$ leaves asymptotic slack exceeding $0.000038$ above $3/32$. The influence of arbitrary choices on all small components has already been removed.

For concentration sum the true optimized large-row costs at every pivot. They lower-bound the completed loss and obey the same mean estimate. A dependency graph on these costs has maximum degree less than $`30\Delta M(1+a(B-1))`$ up to adding one for an empty neighborhood. Indeed each contact can depend on its own reader and at most $a(B-1)$ other readers. Sets of vertices with no edge between them have disjoint resources and component words. Color the graph greedily with $d+1$ colors. Apply Hölder to the exponential moment over colors and the bounded independent-variable moment inequality within each color. For gap $t$ the lower tail is at most $`\exp[-2t^2/(225P(d+1))]`$, since each cost is in $`[0,15]`$. Thus the stated budget gives strict passage probability $`\exp[-\Omega(S/\log S)]`$, even on perfect members of the square-free compact family. The same tail survives a fixed smaller row-edit allowance within the margin and polynomially many attempts. Bounds for mixtures hold when the hypotheses hold conditional on the mixture label. [Predecessor for bounded sharing on the unspread input](one-coupled-row-pair-in-a-single-named-exterior-word.md)

The checker tests all cube permutations and full-projection affine laws, 322,560 rectangular assignments, both signed mixed differences, conditional atom scores, 21,840 decoupling inequalities and 5,070 explicit resource-graph restrictions. Two- and three-column connected restrictions exercise the actual solver in concealed gauges. The fixed-degree lower bound on arbitrary affine matchings uses the full field family and its contact count. These results give a constructor on the displayed family and a readout obstruction on a registered SAT reduction. Constructing a passing word on every reduced YES input remains the missing complexity implication. [Exact checker](../experiments/check_uniform_component_transports.py)
