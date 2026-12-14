# Subexponential time to a passing sampled word on the genuine common-scope SAT family

November 29, 2026. Run the original affine heat bath continuously on one successful regular socket layout of the five-signings-per-triple YES family. Let $k$ be the number of old triples, $u$ the fixed repetition parameter, $P$ the number of printed pivots and $N=60P/D$ the number of named exterior sites. From **any** initial exterior the expected time to a sampled word that is polarized and passes both native orientations is at most
```math
             \mathop{\mathrm{poly}}\nolimits(P)\exp[O(N/k^u)].
```
At that time scale one prescribed draw already misses fewer than $P/1000$ comparisons and has optimized loss below $.035P$ in both native orientations with probability $`1-\exp[-\Omega(N)]`$. These are costs of the sampled exterior itself after choosing its true pivots and private bits. The algorithm uses the printed affine updates and directly scores its words. Its analysis uses the producer's groups. The prior all-YES bound is exponential in the total coherent honest error, which can be extensive at the fixed positive noise. The present exponent is sublinear in $N$ on this growing family. The logarithmic no-hit lower bound and the question of polynomial-time passage on a single trajectory remain. [All-YES joint hitting bound](the-same-trajectory-wait-for-a-polarized-passing-folded-sat-word.md) · [Common-scope family](first-sweep-native-failure-on-genuine-folded-sat-inputs-with-common-triple-scopes.md) · [Early failures](logarithmically-many-consecutive-native-failures-on-genuine-folded-sat-inputs.md)

## Comparing the parallel updates after deleting any signed rows

For any list $B$ of signed binary affine rows let $`W_B(x)`$ count the failures and $`t=e^{-\beta}=1-a\in(0,1)`$. A step keeps each currently satisfied row with independent probability $a$ and draws uniformly from their common affine space. Write $`Z_B=\sum_x t^{W_B(x)}`$, $`\pi_B(x)=t^{W_B(x)}/Z_B`$, and $`P_B`$ for the actual transition kernel. The joint stationary mass of $x,F$ is
```math
 \frac{1}{Z_B}a^{|F|}t^{|B|-|F|}{\bf1}_{\{x\text{ satisfies }F\}} .
```
Conditioning on $F$ recovers the uniform affine draw, including with opposite signed rows in $B$. Thus $`\mathcal E_B(f)=\mathbb E_F\mathop{\mathrm{Var}}\nolimits(f\mid F)`$, and $`\langle f,P_Bf\rangle_{\pi_B}=\mathbb E_F(\mathbb E[f\mid F])^2\ge0`$. The common empty-set update makes the finite chain irreducible.

Delete a set $J$ of rows, leaving $`B_0`$, and write $`m_J=\min_x W_J(x)`$. In the unnormalized pair flows the terms $`F\cap J=\varnothing`$ are **exactly** $`t^{|J|}`$ times the flows of $`B_0`$. All other terms are nonnegative. Also
```math
 Z_B\mathop{\mathrm{Var}}\nolimits_{\pi_B} f
  =\min_c\sum_x t^{W_B(x)}(f(x)-c)^2
  \le t^{m_J} Z_{B_0}\mathop{\mathrm{Var}}\nolimits_{\pi_{B_0}} f .
```
This proves the relaxation comparison
```math
           \mathop{\mathrm{gap}}\nolimits(P_B)\ \ge\space
               t^{|J|-m_J}\mathop{\mathrm{gap}}\nolimits(P_{B_0}). \qquad (1)
```
It charges the maximum number of simultaneously satisfiable deleted rows. On one four-site mask with $j$ copies of each opposed target, the energy is constant while the measured parity flips with probability $t^j/2$. The remaining site freedoms are freshly uniform. Its gap is exactly $t^j$, attaining (1) when all $2j$ rows are deleted. This also explains why the connector count matters even when their preferences balance. Graph Potts cluster comparisons have a related use of auxiliary bonds. Equation (1) follows here for the actual signed affine constraints from their displayed finite joint law. [Ullrich, *Comparison of Swendsen–Wang and heat-bath dynamics*, Random Structures & Algorithms (2013)](https://doi.org/10.1002/rsa.20431)

If $`B_0`$ splits into disjoint site blocks, the original full parallel step on $`B_0`$ factors as the tensor product of the block updates and a uniform refresh on uncovered sites. The nonnegative spectra give gap exactly the smallest block gap. Applying (1) inside each block, even just deleting all of its rows, gives
```math
 \mathop{\mathrm{gap}}\nolimits(P_B)\ge t^{|J|}\min_G\mathop{\mathrm{gap}}\nolimits(P_G)
             \ge t^{|J|+\max_G P_G}. \qquad (2)
```
This comparison pays for deletion once in the stationary pair flows. It applies to arbitrarily long runs of the original connected chain.

## The true layout and a finite-time sample

Use $J$ for **all** omission connector comparisons, and $`P_G`$ for the remaining primary pivot copies in one right group. Raw clones of distinct primary groups are disjoint. Fresh connector sites become uncovered when these rows are deleted. Signed socket permutations and the allowed switches preserve every type's group, hence preserve this decomposition of measured masks.

There are $`\Theta(k^u)`$ right groups. Conditionally on a group, the same five signed clauses occur at each of its $u$ ordered positions. Relative deletion, trimming and rounding keep group occurrence weights within fixed upper and positive lower factors of each other. The tuple ceiling gives total primary weight in $`[A k_v,(1+\tau)A k_v]`$ at a pivot of old list length $`k_v`$, before common injections, complementation and replication. The connected-source printer gives $`J_G/P_G=O(k^{-29u})`$ for the number of incident connector pivots. Every connector meets an old component in its construction; even individual omissions of both old representative sites are covered by charging the entire connector packet to that component. There are at most $`2\cdot31^2`$ such stars per component before common replication against at least $`(M/k_v)^{29}/\tau`$ primary copies. Thus, counting all connector rows including those with entirely fresh measured endpoints,
```math
          \max_G P_G=O(P/k^u),\qquad |J|=O(P k^{-29u}) .
```
This uses the same common primary weights as the published complete source. The number $P$ is polynomial in $k$ at its fixed compiler parameters. [Actual tuple multiplicities](unequal-pivot-stars-from-the-folded-three-query-test.md) · [Omission packets](repeated-star-parities-rigidify-the-full-signed-socket-lift.md#connecting-the-base-without-new-kernel-directions) · [Group-size and connector bounds](logarithmically-many-consecutive-native-failures-on-genuine-folded-sat-inputs.md#the-next-starting-word-is-again-weakly-biased)

Let $`C=|J|+\max_G P_G`$ and use
```math
                    T=\lceil (2N+\beta P+1)e^{\beta C}\rceil .
```
Since $`\pi_{\min}\ge t^P/2^N`$, spectral contraction in $`L^2(\pi)`$, followed by Cauchy–Schwarz, gives total variation at most $`\tfrac12\pi_{\min}^{-1/2}\exp[-T e^{-\beta C}]\lt e^{-N}`$ for a draw at time $T$, uniformly over its starting word. The observation also applies to successive blocks of $T$ sweeps conditional on any past. A designated event of stationary mass $`1-e^{-\Omega(N)}`$ therefore has expected first visit at most $`T/(1-e^{-\Omega(N)})`$. Every original sweep requires a polynomial number of exact opportunity draws and one affine solve on the received rows. From $P=O(k^b)$ for a fixed printer exponent $b$, the exponent is $`O(N^{1-u/b})`$ after enlarging $b$ if necessary. No trajectory restart or change of rate enters this argument.

## A sharper equilibrium score at the original strength

A single honest term previously gave $`\pi(W>.30P)\le \exp[-\Omega(N)]`$ on genuine YES prints. The stronger equilibrium conclusion $`\pi(W\ge P/1000)\lt e^{-2\cdot10^{-5}N}`$ holds on typical successful layouts of the complete genuine YES printer. Only the time bound above needs the disjoint common-scope structure. [Earlier honest-term estimate](recovering-the-fourier-labels-still-misses-the-marked-sat-gibbs-word.md#the-ideal-law-at-the-original-degree)

Write $d=P/N=59522$, $t=(98303/98305)^2$, $`t_1=1-2/d`$, $`\gamma=\log(t_1/t)>0`$. For a fixed word let $`p_v`$ be its smaller fraction of either bit on type $v$, $`b_v`$ its signed mean, $`\lambda_v=n_v/N`$, and $`R=\sum_v\lambda_v b_v^4`$. In the independent signed socket model for this fixed word the probability of a wrong row averages to $(1-A)/2$, where $`A\le(1+225/L)R`$. This follows by bounding each product by the arithmetic mean of the fourth powers at its four sites and using the prescribed cyclic address incidence. The probability of the exact per-pool quotas is $`\exp[-o(N)]`$. Consequently
```math
 \mathbb E_{\rm layout}\!\left[t^{W(x)}{\bf1}_{W(x)\ge P/1000}\right]
 \le \exp\{o(N)-\gamma P/1000-N(1-(1+225/L)R)\}.
```
Indeed $`t^W\le e^{-\gamma P/1000}t_1^W`$ on the tail. Before quota conditioning, multiplying the independent factors $`1-(1-t_1)\Pr(\mathrm{wrong})`$ gives the remaining exponent. [Fourth powers and the actual signed quotas](clone-polarization-at-native-passage-on-the-genuine-folded-sat-lift.md#the-cost-of-the-second-and-fourth-moments)

For binary entropy $H$ in nats and every $`0\le p\le1/2`$,
```math
                   H(p)-[1-(1-2p)^4] < .00036 . \qquad (3)
```
On $`p\le1/512`$ the bracket is at least $cp$, $c=8-24/512$, and $`\sup_p(H(p)-cp)=\log(1+e^{-c})<.00036`$. On the four successive intervals with endpoints $1/512,1/128,1/16,1/8,1/4$, use $`H(p)\le p(1+\log(1/p))`$. Concavity of the bracket on $`[0,1/2]`$ makes its ratio to $p$ at least the right-endpoint value. Each value exceeds $`1+\log(1/p_{\rm left})`$. For $`p\ge1/4`$ the bracket is at least $`15/16>\log2`$.

The number of words of a fixed signed clone profile is at most $`\exp[N\sum_v\lambda_v H(p_v)]`$ and the number of profiles is $`\exp[o(N)]`$. The coherent honest word gives $`Z\ge t^{(1+225/L)2^{-49}P}`$ on every such YES layout. Summing the last display using (3), with $`225/L\le10^{-6}`$, bounds the mean stationary tail by $`\exp[-(0.0000609-o(1))N]`$. Sum over the $`\exp[o(N)]`$ allowed prescribed switch lists before taking the actual separated repair, and apply Markov's inequality to get the stated fixed-layout tail.

The simultaneous measured comparison bound gives $`A_y\ge1-2(.001+.0025)=.993`$ on the complementary event. In particular $`R\ge .993/(1+225/L)`$, so $`S\ge R>.0004`$ and $`R>S/4`$. The native bank plane on each orientation bounds its mean score per pivot by
```math
 (5464125/917504)(.001+.0025)+15(3667/16384)10^{-6}
                           +15\cdot10^{-6}+10^{-5}.
```
The proved simultaneous deviation allowance is $.01335$. Their sum is below $.034223$, giving the advertised strict loss below $.035P$ after the actual pivot and private choices. This statement concerns the original word returned by the chain. The status of an earlier, first polarized word remains governed by the stopped-history calculations. [Native plane and simultaneous bounds](a-six-percent-typed-advantage-passes-the-genuine-folded-sat-verifier.md) · [Conditional verdicts inside one retained fiber](polarization-and-native-verdicts-inside-one-retained-folded-sat-fiber.md)

## Exact comparisons and microscopic control

Two four-site domains with opposed local signs and three signed bridging marks gave 6,144 exact pair-flow comparisons. All 24 rational Dirichlet differences, including those at the original strength, passed an exact positive-semidefinite test. The opposed single-quartet control attained equality at all 24 tested strengths and multiplicities. Twelve integer tuple ceilings were checked without asymptotic rounding.

Two ordinary unconditioned trajectories on the 57,141,120-pivot four-frame prototype were stopped at times fixed before drawing their tapes. Seed 8719 at time five returned costs 165,201,581 and 165,191,616, both above the cutoff of 160,709,400. Seed 3491 at time eight returned 160,080,908 and 160,076,053, both below it. The latter sample had $`S=73/1280,\ R=841/81920\lt S/4`$. Both words used their actual prior queries and a common full completion for their two orientations. Together the private witnesses reproduced 15,840 named microscopic clauses. The finite four-frame example does not have the growing complete bank distribution. [Reproducible exact flows and original-degree runs](../experiments/check_domain_mixing_on_the_continuing_genuine_folded_sat_sweep.py)
