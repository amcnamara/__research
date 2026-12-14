# How much bias in a critical row passes the compact pivot verifier?

On the compact 15+15 SAT reduction, draw one complete exterior word independently in each named component and then optimize the pivots. Write $`q_e`$ for the probability that both exterior literals of row $e$ are false. If $`q_e\in[1/4-b,1/4+b]`$ and their mean is exactly $1/4$, the least possible expected loss per row under these scalar conditions is
```math
 H_b=\frac1{30}\mathbb E\min\{\mathop{\mathrm{Bin}}\nolimits(15,1/4-b),
                              \mathop{\mathrm{Bin}}\nolimits(15,1/4+b)\},
```
with independent binomials. Its strict mean cutoff is at $`b_*=0.00787110065970894\ldots`$. On the actual reduction the measured uniform demand error slightly widens the transition interval. Every reduced YES admits laws with fair individual sites at the upper boundary, given its honest relative exterior pattern. At $`b=b_*`$ their probability of a **strict** pass is at least $1/2-o(1)$.

There are also input-only constructions. On a simple triangle-free exterior graph that admits an orientation with at most 114 outgoing edges per site, a deterministic polynomial-time algorithm returns a strict named word on every signing with distinct component contacts. On a bipartite exterior graph it suffices to have one shore of degree at most 641 in each component, with arbitrary degree on the other shore. Both results allow unbounded component size. The thresholds 114 and 641 have separate sharpness tests for their edge-correlation requirements. [Earlier fair-critical bound](one-coupled-row-pair-in-a-single-named-exterior-word.md) · [Actual compact SAT image](choosing-compatible-local-words-on-the-complete-balanced-printer.md) · [Earlier high-girth Gaussian construction at bounded maximum degree](gaussian-waves-between-different-rows-of-the-balanced-pivot.md)

## The sharp price of independent heterogeneous rows

At each pivot the thirty components are distinct. Let $A,B$ be its two signed critical counts. Their thirty Bernoulli indicators are independent, even though the same component can supply dependent values to different pivots. Optimizing the pivot costs $`\min(A,B)`$ literally. For arbitrary $`0\le l\lt h\le1`$, write $H(x,y)$ for the normalized expected minimum of independent $`\mathop{\mathrm{Bin}}\nolimits(15,x),\mathop{\mathrm{Bin}}\nolimits(15,y)`$ counts. For all $`q_e\in[l,h]`$ with common overall mean $`\bar q`$, the sharp lower bound is the linear interpolation at $`\bar q`$ of the three points
```math
         (l,H(l,l)),\quad ((l+h)/2,H(l,h)),\quad (h,H(h,h)).
```
Equal weights on the pivots are understood. The same proof works for any fixed equal bank size. Earlier coherent-NO soundness bounded a smaller hit rate shared by each sign bank. Here every one of the thirty rates is free and the constraint is on their *overall* sum. [Coherent-bank inequality](a-finite-supporting-line-for-the-degree-thirty-pivot-price.md)

The expected minimum is affine in each Bernoulli parameter separately. Represent a rate by an independent lottery on $l,h$ with that mean. At a corner with $k$ high rates the minimum is attained by putting the first $`\min(k,15)`$ highs on one side. To see this, move a high from the less populated side to the more populated side, exchanging it with a low. After deleting the two positions, the more populated side $U$ stochastically dominates the other $V$. The change in the unnormalized price is $`(h-l)[\Pr(U\lt V)-\Pr(V\lt U)]\le0`$. The comparison follows by coupling $U$ above an independent copy of $V$ and using symmetry with the other independent $V$.

From zero through fifteen highs the increments of this polarized price decrease. Each next increment is $`(h-l)\Pr(U\lt V)`$ with $U$ the growing fourteen-position remainder of the side being filled. From fifteen through thirty the same concavity holds on the second side. Each sequence lies above its endpoint chord. The two chords form a convex function, since
```math
  30[H(l,l)+H(h,h)-2H(l,h)]
       =\sum_{j=1}^{15}[\Pr(\mathop{\mathrm{Bin}}\nolimits(15,h)\ge j)
                         -\Pr(\mathop{\mathrm{Bin}}\nolimits(15,l)\ge j)]^2 .
```
Jensen's inequality applies first to the high-count lottery and then across pivots. Mixtures of the three corner types attain the interpolation at rationally representable proportions. For $`h\le1/2`$ this is realizable by named fair site bits. Start with one fair spin of a pair and make its signed partner equal with probability $`2q_e`$. Different pairs can have independent roots. A chain of stars can identify one endpoint across each join using different pairs at consecutive joins. Its exterior components are trees, on which the prescribed edge agreements can still be sampled independently from a fair root. This realizes the same per-star laws on connected inputs.

Set $l=1/4-b,h=1/4+b$, $`0\le b\le1/4`$. Then $`H_b=H(l,h)`$ is strictly decreasing on $`0\lt b<1/4`$. Lowering a low-rate parameter costs the probability its fourteen other trials have fewer hits than the fifteen high-rate trials. Raising a high parameter gains the reverse comparison with fourteen high and fifteen low trials. The first probability strictly exceeds the second by monotone coupling from equal rates. At $b=0$ the price is $`0.0939040088981541\ldots`$, and at $b=1/4$ it is zero. Thus $`H_{b_*}=3/32`$ has a unique solution. Binomial tails give exact rational enclosures on both sides of this algebraic number.

In the unmodified compact reduction every exterior word has total critical fraction within $`18\eta`$ of one quarter, with $`\eta=2^{-25}`$. If every individual site is fair, the signed unary contributions vanish in expectation and the all-word signed edge estimate $`|Q|\le32\eta`$ gives error at most $`8\eta`$. At a given deficit $`a\le b`$ the left chord gives $`H_b-(a/b)[H_b-H(l,l)]`$. The following are exact endpoint checks using consecutive multiples of $`10^{-12}`$. At the lower value the lower bound strictly exceeds $3/32$, and at the next value it is strictly smaller. Every smaller rate box is contained in the tested lower box. [Uniform estimates before and after degree disclosure](choosing-compatible-local-words-on-the-complete-balanced-printer.md#thirty-distinct-right-questions)

| Allowed mean deficit | Lower tested $b$ | Upper tested $b$ |
| --- | --- | --- |
| $`18\eta`$ | 0.007865115828 | 0.007865115829 |
| $`8\eta`$ | 0.007868441347 | 0.007868441348 |
| zero | 0.007871100659 | 0.007871100660 |

At fixed positive slack the probability of strict passage under those lower bounds is $`\exp[-\Omega_\eta(s/\sqrt{\log(s+3)})]`$. Changing one component word affects at most its number of rows, the maximum is $`O_\eta(\sqrt{\log(s+3)})`$, and these counts sum to $s$. This bounded-differences estimate applies on both promises. For a supplied rational probability table on each component, evaluate all $`q_e`$ and their true independent-bank price. Fix a supported word at each component to minimize the remaining conditional expectation. The computation is polynomial in the input and the tables and gives an original word with at most the computed loss. All component tables on the compact family can be written with $`s^{1+o(1)}`$ total entries. [Exact table readout](../experiments/critical_bias_of_independent_exterior_components.py)

## Honest correlations and strict passage at the endpoint

On every nontrivial YES image the folded honest word has opposite signed exterior bits at every false pivot literal. Filtering, coherent lifts and extension along the fresh joining or degree-disclosure trees preserve this property. Supply the relative values of the honest exterior bits separately within each component. Flip the supplied pattern by an independent fair sign in that component with probability $`\lambda`$, and otherwise draw independent fair bits at all its sites. Its site marginals are fair. A signed pair that was opposite has critical probability $`(1-\lambda)/4`$, and an equal pair has probability $`(1+\lambda)/4`$. At an honest pivot the entire active bank has the lower rate. All inactive rates are at most the upper rate. Thus the expected optimized loss is at most $`sH_{\lambda/4}`$. The supplied relative patterns by themselves give perfect bulk words after component flips and pivot optimization. Finding the patterns on every received YES remains an algorithmic premise. [Location of all honest parity defects and literal lift](almost-odd-honest-words-and-interpolation-on-the-balanced-shore.md)

A fixed strict mean improvement gives failure probability at most $`\exp[-\Omega_\eta(s/\sqrt{\log(s+3)})]`$ in the compact size regime. At the algebraic endpoint a variance estimate supplies a different guarantee. For each component let $`U_C`$ be the uniform word law, $`\nu_C=(1-\lambda)U_C+\lambda J_C`$ the preceding mixture, $`r_C=U_C/\nu_C`$, and $F$ the total optimized loss. Write $`U,\nu`$ for the corresponding product laws. Let $`\mathcal A`$ contain all nonempty subsets of the thirty components at any one pivot. With $`Z=\sum_{S\in\mathcal A}\prod_{C\in S}(r_C-1)`$, independence gives
```math
 \mathbb E_\nu Z=0,\qquad
 \mathbb E_\nu FZ=\mathbb E_U F-\mathbb E_\nu F,\qquad
 \mathbb E_\nu Z^2\le(s/30)[(1-\lambda)^{-30}-1].
```
For the middle identity apply the density expansion to each local cost. Terms involving a component outside that star vanish. Distinct support products are orthogonal, and each squared factor has expectation at most $`(1-\lambda)^{-1}-1`$, proving the last inequality. Under $U$ all sixty sites at a pivot are independent, so $`\mathbb E_U F=sH_0`$. At $`\lambda=4b_*`$, Cauchy–Schwarz now gives $`\mathop{\mathrm{Var}}\nolimits_\nu F\ge c s`$ for an absolute $`c>0`$.

The local costs are bounded by fifteen. Join two pivots in a dependency graph whenever they share a component, giving maximum degree $`O_\eta(\sqrt{\log(s+3)})`$. For every fixed $`j\ge3`$ the $j$-th cumulant of their sum is bounded by $`C_j s(1+\Delta_{\rm dep})^{j-1}`$. Indeed a joint cumulant vanishes for a disconnected index tuple, each connected tuple can be exposed along one of finitely many rooted trees on $j$ positions, and the joint cumulant of bounded entries is bounded in terms of $j$. Repeated indices are included. Dividing by the $j$-th power of the standard deviation gives a quantity tending to zero. The normalized centered moments therefore converge to the Gaussian moments, which determine their distribution. Consequently $`\liminf\Pr_\nu(F<3s/32)\ge1/2`$. This includes the strict inequality when the cutoff is an integer. [Janson, Annals of Probability 16 (1988), dependent-sum cumulant method](https://doi.org/10.1214/aop/1176991903)

One may use a rational $`\lambda_s\le4b_*`$ within $`s^{-2}`$ of the endpoint, found by bisection of the fixed binomial polynomial. The candidate mean increases by $O(1/s)$, by coupling the thirty rates. Its variance is still $`\Omega(s)`$, so the same strict-passage lower limit holds and no exact algebraic coin is required. Every side of the existence calculation uses the original named output. On NO each such output fails the verifier. This conditional reconstruction and the scalar lower bound leave a gap of less than $`2.7\cdot10^{-6}`$ in $b$ for fair sites at the specified fixed compiler error. That interval shrinks to zero with the compiler error.

## Producing the biases from the input signs

Take a simple triangle-free exterior graph with distinct component contacts at every pivot. Work in spins $`Y_v\in\{-1,1\}`$ with fair single-site marginals. For a row with pivot $p$ and exterior literals $a,b$, prescribe the edge correlation
```math
 \mathbb E\,Y_{|a|}Y_{|b|}
     =-r\,\mathop{\mathrm{sgn}}\nolimits(p)\mathop{\mathrm{sgn}}\nolimits(a)\mathop{\mathrm{sgn}}\nolimits(b).
```
This makes every positive-bank rate $(1-r)/4$ and every negative-bank rate $(1+r)/4$, which gives exact mean $`sH_{r/4}`$ for any signing. The remaining task is a simultaneous construction on the actual sites for arbitrary requested edge signs $`\sigma_{vu}`$.

Find an orientation of maximum outdegree $D$ by assigning each edge to one of $D$ slots at a tail. A bipartite integral flow tests this condition, equivalent by Hall's theorem to $`|E(H)|\le D|V(H)|`$ on all subgraphs. This is the pseudoarboricity bound and permits arbitrarily many incoming edges. [Hakimi, Journal of the Franklin Institute 279 (1965)](https://doi.org/10.1016/0016-0032(65)90340-6)

Give every vertex its own independent fair sign $`X_v`$. At $v$ read $`X_v`$ and the signed $`X_u`$ at its outgoing neighbors, padding the latter list to $D$ with private fair signs. Use an odd rule symmetric in those $D$ entries, with conditional mean $`X_v g(T)`$ for $`T=X_v\sum_{i=1}^D X'_i`$, where $`X'_i`$ are the signed neighbor or padding entries. The law of $T$ is that of a sum of $D$ independent fair signs. The own-bit and one signed neighbor-bit coefficients are
```math
                      A=\mathbb E g(T),\qquad
                      B=\mathbb E[Tg(T)]/D .
```
Across the directed edge $`v\to u`$ the underlying lists share just $`X_u`$, by triangle-freeness. Conditional on this bit the two outputs are independent. Their means given it are $`\sigma_{vu}B X_u`$ and $`A X_u`$. Thus the correlation has the requested sign and common magnitude $AB$.

For fixed $`A\ge0`$, moving response mass to larger $T$ maximizes $B$. Consequently the maximum $`r_D`$ of $AB$ is attained with $g=-1$ below a threshold, $g=1$ above and one fractional tie value. Sweep the $D+1$ binomial masses in increasing order and maximize the quadratic $AB$ on each tie segment using exact rationals. Ignoring one random port proves $`r_D`$ is nonincreasing in $D$. The check gives
```math
\begin{array}{c|cc}
 D&r_D&H_{r_D/4}\\ \hline
 114&0.03152094427489567\ldots&0.0937496425625465\ldots\\[0pt]
 115&0.03132729127299332\ldots&0.0937515320985207\ldots .
\end{array}
```
Padding to 114 suffices on every eligible graph.

There is a matching obstruction for rules with one fair shared bit per vertex on this oriented neighborhood, even allowing different nonlinear rules and independent private randomness at every vertex. On a balanced $2D$-regular orientation write $`A_v`$ for the absolute own-bit coefficient and $`B_{vu}`$ for each absolute outgoing-bit coefficient of its fair output. The correlation magnitude on $`v\to u`$ is $`B_{vu}A_u`$. Changing signs of individual inputs makes these coefficients nonnegative at a vertex. Odd symmetrization and a random outgoing permutation keep its own coefficient and replace the others by their mean $`\bar B_v`$. The extremum just proved gives $`A_v\bar B_v\le r_D`$. Multiplying over the edges and using AM–GM gives
```math
              \prod_{v\to u} |\mathbb E Y_vY_u|
                 \ \le\ \prod_v (A_v\bar B_v)^D
                 \ \le\ r_D^{|E|}.
```
Replace every vertex of a five-cycle by $D$ independent sites and every cycle edge by a complete bipartite graph. This triangle-free nonbipartite graph is $2D$-regular, and every admissible maximum-outdegree-$`D`$ orientation has indegree and outdegree $D$ throughout. The restriction established at 115 concerns simultaneous edge magnitudes in this one-bit model.

On a bipartite component choose a shore of maximum degree $D$ and point all its edges toward the other shore. Use the root signs as outputs on that other shore. At each tail take the majority of its requested signed root bits, padding to $D$ and using a fair independent tie. The common correlation magnitude is
```math
            r=\mathbb E\left|\sum_{1}^{D}X_i\right|/D
               =\binom{2\lfloor D/2\rfloor}{\lfloor D/2\rfloor}/4^{\lfloor D/2\rfloor}.
```
The resulting mean fractions are $`0.0937495848641519\ldots`$ at $D=641$ and $`0.0937500652078913\ldots`$ at $D=642$. This is the sharp radius for arbitrary prescribed signs on the one-bounded-shore class even with unrestricted joint site laws. In $`K_{D,2^D}`$ request a different one of all the sign columns $`t\in\{\pm1\}^D`$ at each bounded-shore site. At fixed hub values $x$ even the best column outputs have total signed correlation score at most $`\sum_t|\sum_i t_i x_i|=2^D\mathbb E|\sum_i X_i|`$. Averaging proves the claimed upper bound on any simultaneous margin. In both constructions arbitrarily smaller magnitudes per edge are realized by multiplying that input port by a fresh private sign with the desired attenuation. This also proves inclusion of the entire corresponding cube in the polytope of named edge correlations.

The implementation first detects the bounded shore or a valid directed orientation. To fix root signs by conditional expectation, price an edge by conditioning on its one shared root. At each endpoint the other unfixed neighbor signs have a binomial sum. After the roots are fixed, output signs are independent given them because padding and tie decisions are private. Fix the remaining site bits by the same conditional comparison. A star price is a convolution of its two independent Bernoulli banks at every step. This takes polynomially many rational operations of polynomial bit height at the stated fixed bounds, without enumerating large components. Original role recognition requires proper balanced clauses with identifiable pivots. A failing structure check can be reported in polynomial time. The microscopic readout reconstructs the named ordinary rows before generating the word and attains exactly its ordinary loss on either printer. [Input-only constructor](../experiments/critical_bias_of_independent_exterior_components.py) · [Pointwise native score](lean-pointwise-loss-for-both-five-row-printers.md)

## Signed tests of the boundary

A tile uses thirty distinct $`K_{a,n}`$ components on common edge labels with even $a,n$. There is one pivot per edge label. Its positive slots are successive rotations of $`\{0,\ldots,13,15\}`$ modulo 30. This set has no translation equal to its complement. Once all rotations occur, no two component slots have opposite pivot signs throughout, so the earlier whole-component coupling finds no pair. Independently in every two successive component slots, partition the common edge labels into disjoint $`2\times2`$ rectangles. In the eight rows of each double rectangle every site column and every pivot column occurs evenly. Give their odd-parity equations inconsistent right-hand sides. These certificates partition the rows and force at least $s/8$ failed odd equations. Arbitrary such right-hand sides admit exterior signs making the zero exterior plant pass the ordinary disjunctions, since both exterior parities admit a true literal at a false pivot. Tile an even square torus by identifying a hub from one of four distinct components across each edge according to an edge coloring. Each merged component still has its bounded-degree shore, and an untouched component in every tile connects all of its pivots. The pivot–component graph has the torus as a minor. Growing $n$ gives unbounded hub degrees as well as unbounded width. Choose degrees different from thirty, including after gluing, for ordinary degree-based pivot recognition.

The 1,440-row control had 180 disjoint odd contradictions. The complete independently gauged bare and decorated words lost 21 and 16 at an original cutoff of 135. The 15,360-row torus word lost zero. Adding a five-cycle at one site of every component gives a nonbipartite directed test. On 390 clauses the literal score was zero with the full 114-slot rule at expected loss $36.5623606$, strictly below $36.5625$. The replay checked 1,284 rate corners, 320 heterogeneous banks, 98,304 products in the variance comparison, 32,200 root atoms for vertex-specific rules and 1,216 true row marginals in the honest mixtures. Both rational bracketing and original clause counts are part of the replay. [Complete checker](../experiments/check_critical_bias_of_named_exterior_components.py)

A companion input-only search enumerates signed cut vertices in each compact component and projects their empirical means onto the requested intervals. Both constant pivot boundaries fail on a clique torus where this search gives a perfect ordinary and microscopic word from either reference. On the unchanged reduction usable uniformly random references are exponentially rare. [Signed box search and reference bound](searching-the-exterior-cut-polytopes-for-biased-pivot-rows.md)

On the compact YES image the biased law uses a supplied relative pattern. On the recognizable degree classes it is generated from the input and returns a strict word deterministically. The density bound $`n_E\le40\eta s`$ places the nontrivial original compact reduction above both of these orientation budgets. Producing a suitable bias pattern or another verified word on every reduced YES remains open. A uniform BQP construction there would put SAT in BQP and would give $P=NP$ under the external premise $P=BQP$.
