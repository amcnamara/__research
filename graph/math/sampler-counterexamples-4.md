# Connected SAT counterexamples for clause-dependent spin samplers

[All notes](README.md) · [Full source](../../branches/sampler-counterexamples.md) · [Part 1](sampler-counterexamples-1.md) · [Part 2](sampler-counterexamples-2.md) · [Part 3](sampler-counterexamples-3.md) · **Part 4**

[Source line 2382](../../branches/sampler-counterexamples.md#L2382)

Let $`\lambda`$ denote the compiler's soft penalty for one violated body clause. After summing the private gate bit of a padded clause with literal values $(u,v,v)$ at homogeneous selector $a$, its factor is

```math
 G_a(u,v)=\sum_{z=0}^1\lambda^{[z\ne(a\land\neg u)]+[z=1,\ v=0]}.
```

At $a=1$ it is $`1+\lambda`$ when $v=1$, $`1+\lambda^2`$ when $v=0,u=1$, and $`2\lambda`$ when $v=u=0$. At $a=0$ it is $`1+\lambda`$ when $v=1$ and $`1+\lambda^2`$ otherwise. The two clauses on an edge consequently have constant passive factor $`A=(1+\lambda)(1+\lambda^2)`$. Their active factor is $A$ on agreement and $A t$ on disagreement, where

```math
                       t=\frac{2\lambda}{1+\lambda^2}.
```

This calculation includes both private gates at finite temperature. In the isolated active sector, with the rewards also summed, the weight of $x$ is exactly $`2^N A^{|E(G)|}t^{|\partial D|}`$, where $`D=\{i:x_i\ne h_i\}`$. In particular a single leaf copy disagrees with its parent with conditional probability $`t/(1+t)=2\lambda/(1+\lambda)^2`$.

Let $`\pi_h`$ be the normalized *physical* law and $X$ its original source word. Define

```math
 E_h=\{\min(d_H(X,h),d_H(X,\bar h))\le n/64\}.
```

```math
             \pi_h(E_h)\ \ge\ 1-\tfrac1{32}-2(7/8)^n\ >\ \tfrac12 .
```

To prove it, remove the common physical edge and bridge scales. At each $x$ the active-majority weight is at most $`(1+\zeta)^N b_+^M`$ times its isolated homogeneous active weight. The denominator includes at least $`b_-^M2^N A^{|E(G)|}`$ from the single source word $h$ at homogeneous active selectors. These bounds follow by the compiler's selector comparison at fixed nonselector values and then summing. The passive-majority probability on any YES is at most $1/32$. With at most $8n$ source clauses choose the compiler's square selector count $`N=\lceil\sqrt{n+m}\rceil^2\le16n`$. Write $R=1.01(1+1/400)$, so $`(1+\zeta)^N(b_+/b_-)^M\le R^N`$. From $`4\lambda^{\gamma/16}\le1/16`$ and $`0<\gamma\le1`$, we have $`\lambda\le2^{-96}`$, hence $`t\le2^{-95}`$. [Selector, bridge and penalty bounds](../../branches/interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

Use the nearer of $`h,\bar h`$ to count the bad words, allowing both in a tie. For each distance $`j>n/64`$, insert the factor $`2^{32j-n/2}\ge1`$. Expansion now bounds the total bad active-majority probability by

```math
 2R^{16n}\sum_{n/64\lt j\le n/2}\binom nj t^{\beta j}
 \ \le\ 2\left[\frac{R^{16}(1+2^{32}t^\beta)}{\sqrt2}\right]^n
 \ <\ 2(7/8)^n .
```

Indeed $`95\beta>42`$ and $`R^{16}(1+2^{-10})/\sqrt2<7/8`$. This argument uses the original bridge strength and includes nonhomogeneous selectors.

[Source line 2412](../../branches/sampler-counterexamples.md#L2412)

Fix one proposal rule. It may use the whole unsigned wiring, all vertex identifiers and arbitrary shared random coins independent of $h$. After fixing these coins, the output $`X_v`$ may use any edge signs whose two endpoints lie in a specified vertex set $`P_v`$ containing $v$. The sets can depend on the wiring and coins. They are chosen independently of $h$, and each source vertex belongs to at most $k$ sets. Signs can be queried adaptively within a set. The rest of the proposed physical configuration can be generated arbitrarily. Now allow a library of $L$ such rules. The sampler may use **all the clauses** to select a rule or choose its mixture weights.

For some signing $h$ the full relative second moment satisfies

```math
 C(\pi_h,q_h)=\sum_\omega\frac{\pi_h(\omega)^2}{q_h(\omega)}
 \ \ge\ \frac{2^{(1-H_2(1/64))n/k}}{8L},
```

where $`H_2`$ is binary entropy in bits. A missing positive-weight outcome gives infinite $C$. The finite event proof also applies to full-support proposals.

Draw all $`h_i`$ independently and uniformly. At fixed coins the error indicator $`B_v=X_v\oplus h_v`$ is fair. Complementing all hidden bits in $`P_v`$ preserves every edge sign read by $v$ and reverses that indicator. Each independent hidden bit enters at most $k$ indicators. For nonnegative functions $`f_v`$ of their respective sets, iterated Hölder gives $`\mathbb E\prod_v f_v\le\prod_v(\mathbb E f_v^k)^{1/k}`$. At each independent coordinate apply Hölder to its at most $k$ incident factors, padding with ones, then integrate the next coordinate. Applied to $`f_v=\exp(zB_v)`$ and optimized over $`z<0`$, this gives

```math
 \Pr\!\left[\sum_v B_v\le\delta n\right]\le
 \inf_{z<0} e^{-z\delta n}\big[(1+e^{kz})/2\big]^{n/k}
 =2^{-(1-H_2(\delta))n/k}
 \quad (0<\delta<1/2).
```

The complemented indicators give the other tail. The estimate persists after averaging the shared coins. Sum over the $L$ rules before selecting $h$. Some $h$ has total probability assigned to $`E_h`$ at most $`2L\,2^{-(1-H_2(1/64))n/k}`$, and every clause-selected mixture is bounded by this sum. Finally Cauchy–Schwarz on the full configurations gives $`C\ge\pi_h(E_h)^2/q_h(E_h)`$. The concentration tool is the established read-$`k`$ inequality. Its application here uses the literal-sign symmetry and the independently proved physical mass of $`E_h`$. [Gavinsky, Lovett, Saks and Srinivasan, *A Tail Bound for Read-k Families of Functions*](https://arxiv.org/abs/1205.1478)

Reading all signed clauses incident to a source radius-$`r`$ ball permits $`P_v`$ to be the radius-$`(r+1)`$ ball. Thus $`k\le1+8\sum_{j=0}^r7^j`$. On the fixed physical wiring an analogous radius bound holds with $`k=O(D^{r+1})`$ for a constant $`D>1`$. Each edge sign is printed at a bounded number of physical slots, each slot lies in boundedly many radius-$`r`$ balls up to the factor $`D^{r+1}`$, and each hidden vertex is incident to at most eight signed edges. Include $v$ itself in each footprint. Consequently polynomial libraries have exponential cost at constant radius and superpolynomial cost whenever $`n/k\gg\log n`$. The signing may depend on the rule library. A global traversal can recover the offsets from the very same clauses.

[Source line 2434](../../branches/sampler-counterexamples.md#L2434)

For **every** signing, allow a proposal to preprocess all clauses and choose the order in which it commits source bits adaptively. Suppose that, given the past and the next index, each bit value always has conditional probability at least $1/32$. Then

```math
                         C(\pi_h,q_h)\ge e^{n/256}/8 .
```

For either fixed target $h$ or $`\bar h`$, every next bit disagrees with the target with conditional probability at least $p=1/32$. The mismatch count stochastically dominates $`\mathrm{Bin}(n,p)`$, by drawing a fresh uniform variable at each step and coupling the mismatch to an event of probability $p$. The multiplicative Chernoff bound at $np/2=n/64$ is $`\exp(-np/8)`$. Sum the two tails and apply the physical event bound. Mixtures of kernels with that probability floor inherit the bound. In particular it applies to the proposed global choice of an exact satisfying phase followed by independent $1/32$ bit errors. Even a sampler that knows the solutions must model how rarely some defects occur.

**Exact sampling on the same source.** Choose common fixed compiler constants sufficiently strong for both the physical event bound and three-chart rejection. The latter uses a passive zero reference and active references $`h,\bar h`$, integrates the homogeneous private gates at the actual source word, and samples the correlated source, selector and bridge defects by augmented rejection. Its accepted full output has law $`\pi_h`$ and therefore $`C(\pi_h,\pi_h)=1`$. The event $`E_h`$ also quantifies the distributional error of the floor-constrained proposals. Their total variation distance from $`\pi_h`$ is at least $`1-1/32-2(7/8)^n-2e^{-n/256}`$, by subtracting their upper bound on $`q_h(E_h)`$ from the physical lower bound above. The exact algorithm uses an evaluable acceptance ratio on the augmented space. [Three-chart proof](../../branches/frustrated-spin-charts.md#three-source-and-selector-reference-choices) · [Large-component rejection](../../branches/causal-polymer-rejection.md#a-proposal-with-evaluable-probabilities-including-large-components)

[Source line 2444](../../branches/sampler-counterexamples.md#L2444)

If the queried forest leaves $h$ components, complete its gauge arbitrarily, draw that representative's homogeneous active equilibrium and flip the unresolved orientations fairly. For any fixed $`0\lt t<1`$, polynomial active relative moment is possible exactly when $`h=O(\log n)`$, even when optimizing over the orbit probabilities for a worst-case consistent signing. The crossing-edge errors of every invariant proposal are fair on a quotient tree. Their equilibrium Fourier coefficients give the lower bound $`(1+((1-t)/(1+t))^2)^{h-1}`$. On the $s$ connected rows of the square Margulis graph at the compiler odds, the optimal moment is asymptotic to $`2^{s-1}`$. [Orbit formula, boundary bounds and checker](../../branches/thermal-orbits-of-a-fixed-gauge-forest.md)

[Source line 2448](../../branches/sampler-counterexamples.md#L2448)

Integrate the signed edges along a spanning tree and check the other edges. This recovers $h$ up to one common complement in linear graph time. In the homogeneous active sector initialize the bits at either recovered solution with a fair coin. Greedily color the loopless graph with at most nine colors. Sweep the colors once, drawing each bit by its exact active conditional against the current neighbors. In coordinates measured from the chosen reference, the probability of a one at degree $d$, with $j$ current ones among its neighbors counted with multiplicity, is

```math
                             \frac{t^{d-j}}{t^j+t^{d-j}} .
```

[Source line 2454](../../branches/sampler-counterexamples.md#L2454)

This candidate passes the event test. Every final one has an ancestor in an earlier color that was one, or was itself drawn as one with all neighbors zero. In the latter case its conditional probability is at most $t$. Tracing at most eight edges back gives fewer than $8^9$ possible sites for such a draw, so the expected fraction of defects is at most $8^9 t$. Markov gives active proposal mass at least $`1-64\cdot8^9t`$ on $`E_h`$. The global preprocessing bypasses the local-view bound, and the conditionals at an aligned neighborhood can be much smaller than $1/32$.

For an explicit full-support trial, mix the active proposal and the passive source product law with equal weights. In the latter each source bit has probability $`\lambda/(1+\lambda)`$ of one. Draw selector defects about the chosen phase with fixed positive odds $`\lambda`$. Given the resulting source and selectors, draw private gates and rewards from their isolated conditional factors. Given the complete Boolean word, sample the physical ternary ring exactly by conditioning on its first spin and using three-state transfer matrices. The marginal proposal probability sums the passive and two active contributions. All weights have polynomial bit length and exact rational draws use expected polynomial time. On a single Margulis expander the count of defects on the first greedy color separates the active sweep from equilibrium at every fixed $`0\lt t<1`$. Under either starting phase that class has independent frozen-neighbor probabilities. Under equilibrium each site's two conditional probabilities exceed its smaller frozen-neighbor probability by at least $`t^{14}(1-t^2)/8`$ when any other sites of the class are pinned. Concentration gives exponential active second moment. On balanced signings, sufficiently strong fixed selector and bridge parameters give exponential full physical second moment even after mixing in the passive product. [Proof, parameter comparison and reproducer](../../branches/first-color-defects-on-a-single-expander.md) Three-chart rejection already gives an exact full physical sample at sufficiently strong fixed parameters on that family. [Exact sampler](../../branches/frustrated-spin-charts.md#three-source-and-selector-reference-choices) · [Earlier signed-core sampler](../../branches/signed-source-core-sampling.md#sc-gas-two-types-of-boolean-defects)

[Source line 2460](../../branches/sampler-counterexamples.md#L2460)

On the $`4\times4`$ torus set $`h_{ij}=[i<2]`$. With probability $3/4$, a local rule chooses a single fair bit $b$ and outputs $`X_v=b\oplus\sigma_{v,f(v)}`$, where $`f(i,j)=(i+2j+1,j)\pmod4`$. With probability $1/4$ it outputs a uniform source word. The map $f$ permutes the vertices, so the first component disagrees with each solution on exactly eight sites. Here $`E_h=\{h,\bar h\}`$, the proposal mass is exactly $1/131072$, and the physical bound gives **$`C\ge32768`$** for any completion to a full proposal. The same rule and balanced half-torus signing work at every even side length. The checker generates the clauses, verifies the gate factors, tests the gauge and read-overlap calculations, and checks the example exactly. [Reproducer](../../experiments/sampler_local_views.py)

[Source line 2471](../../branches/sampler-counterexamples.md#L2471)

Choose a multiple $s$ of eight. Take two copies of the Margulis graph above with $m=s^2$ vertices each and $n=2m$ vertices in total. Connect them by a matching of $b=m/64=n/128$ edges. For definiteness connect vertex $64i$ in one copy to vertex $64i$ in the other, $`0\le i\lt b`$, using the torus indices $xs+y$. Put the two padded equality clauses on every edge with sign zero. The source has exactly two models. Degrees in each original copy lie between four and eight after loops are removed. In each coordinate at least one of the two forward moves by $2j$ or $2j+1$ is nonzero modulo $s$, and it also has a reverse incidence. The matching raises the maximum degree to at most nine. The new graph stays an expander. For a vertex set of size at most $m$, when both intersections are minorities the internal edges already give expansion $`\beta`$. Otherwise let $d$ be its symmetric-difference distance to the nearer whole copy. Its internal boundary is at least $`\beta d`$, and at least $`\max(0,b-d)`$ matching edges still cross. The boundary is at least $`\beta b`$, hence at least $`(\beta/64)`$ times the size of the set. In particular the connected sources have linear treewidth.

**Theorem.** Initialize at either exact global solution and greedily assign each vertex the smallest available color in any vertex order. Update the color classes in increasing order once, using the exact active homogeneous conditional given the present neighbors at every vertex, with fresh independent draws within a color. Allow arbitrary clause-dependent mixtures over these orders and initial solutions, and allow the passive source product with one-bit odds $`\lambda`$ as another component. The completion to physical variables is arbitrary. Every such proposal has

```math
                                  C(\pi,q)>2^{14n}/4.
```

Let $`x_*`$ be identically zero in the first copy and identically one in the other. It disagrees on exactly the $b$ joining edges. At active homogeneous selectors, its isolated weight is $`2^N A^{|E|}t^b`$. Every active source word contributes at most $`2^N A^{|E|}`$, and the full passive homogeneous partition is at most $`(1+\lambda)^{2N}\le2^N`$. Apply the physical bridge bounds and sum the selector minorities as above. Here the source has at most $9n$ clauses and $`N=\lceil\sqrt{n+\#\mathrm{clauses}}\rceil^2\le16n`$. Thus

```math
                         \pi(X=x_*)\ \ge\ \frac{t^b}{2(2R^{16})^n}.
```

[Source line 2484](../../branches/sampler-counterexamples.md#L2484)

The first greedy color is a maximal independent set. In the copy opposite the initialization, every vertex except possibly the $b$ matching endpoints is covered by the closed neighborhood of a first-color vertex **in that copy**. Each such neighborhood covers at most ten vertices. At least $(m-b)/10$ first-color vertices must therefore flip. Every neighbor still equals the reference when these draws are made. Each required flip has probability at most $t^4$, and a subsequent color never revisits a bit. The passive product gives the same mixed word probability at most $`\lambda^m`$. All components consequently assign it probability at most $`t^{2(m-b)/5}`$. Using this single source event,

```math
 C\ \ge\ \frac{t^{2b-2(m-b)/5}}{4(2R^{16})^{2n}}
   =\frac14\left[\frac{t^{-29/160}}{4R^{32}}\right]^n
   >\frac{2^{14n}}4 .
```

The last inequality uses $`t\le2^{-95}`$. It holds for every choice of mixture weights. The proof charges a single pass in greedy-color order from a uniform global orientation. Additional passes, different initial region orientations or a new ordering rule have their own probability laws.

[Source line 2494](../../branches/sampler-counterexamples.md#L2494)

Sample each region's internal word modulo global complementation, using a canonical representative with one named bit zero. These proposals may depend on all clauses and should have evaluable probabilities. Given both representatives, let $j$ of the $b$ crossing signed equalities disagree when the representatives are used as they stand. Choose the first region's absolute orientation fairly. Give the two possible relative orientations probabilities proportional to $t^j$ and $`t^{b-j}`$. This takes $O(b)$ work and is exactly the conditional orientation law of the homogeneous active source. For the two perfectly aligned interiors of the example the mixed orientation has probability $t^b/(1+t^b)$.

Write $`p_A,p_B`$ for the isolated active laws on the two relative words *before* inserting the crossing edges. Their product is tilted by $`w=t^j+t^{b-j}`$ to give the coupled relative-word law $`p_{AB}`$. Matching the orientation conditional exactly cancels its contribution to the importance weights. For independent proposals $`q_A,q_B`$ on relative words this gives

```math
 C_{\rm active}=C(p_{AB},q_A q_B)
 \ \le\ 4t^{-2\lfloor b/2\rfloor}\,C(p_A,q_A)\,C(p_B,q_B).
```

Indeed $`t^{\lfloor b/2\rfloor}\le w\le2`$, so the density of $`p_{AB}`$ relative to $`p_Ap_B`$ is at most $`2t^{-\lfloor b/2\rfloor}`$. For one joining edge $w=1+t$ is constant and the exact second moment is the **product** of the two regional second moments. For $`b=O(\log n)`$ at fixed strength the worst-case overhead is polynomial. For the specified indexed linear matching, a joint four-orientation sampler now produces the reweighted interiors exactly at all original strengths. Including the selector and bridge terms gives an exact full physical sampler on the contiguous packet ordering. [Endpoint bound and sampler](../../branches/sampling-the-matching-weighted-expander-interiors.md)

[Source line 2509](../../branches/sampler-counterexamples.md#L2509)

Draw the two rows of a periodic $`2\times k`$ ladder independently from their exact isolated laws, modulo complementing each row. After seeing both interiors and every clause, draw their two orientations from the exact conditional rung law. For every fixed disagreement odds $`0\lt t<1`$, the relative second moment against the isolated homogeneous active source satisfies

```math
 C_k\sim \tfrac12 B(t)^k,\qquad B(t)>1 .
```

Here $`C_k=\sum_x P(x)^2/Q(x)`$ for the normalized target and proposal. At $t=1/4$ the base is $`1.3087489377\ldots`$ and $`C_{64}`$ is about 15.06 million. The error comes from how often the independently drawn interiors can be aligned across the rungs.

Take two $k$-cycles, $`k\ge3`$, and connect corresponding columns by one equality edge each. Print the two zero-sign padded equality clauses on each edge as in the signed-expander construction. This connected, satisfiable bounded-occurrence source has $2k$ variables, $6k$ clauses and two satisfying words. At homogeneous active selectors in the isolated model, summing the private gates gives the source weight $`t^{h+j}`$, up to a common constant. Here $h$ counts disagreements on the two horizontal cycles, $j$ counts disagreements on the $k$ rungs, and $`t=2\lambda/(1+\lambda^2)`$ at compiler penalty $`\lambda`$. [Gate calculation](../../branches/sampler-counterexamples.md#a-connected-source-with-two-concentrated-phases)

Let $`Z_k(s)=\sum_x t^{h(x)}s^{j(x)}`$. Under the independent absolute row law $`P_0`$, the partition function is $`Z_k(1)`$. On each pair of relative words the rung factor summed over relative orientation is $`w=t^j+t^{k-j}`$, independent of which representatives are used. The target and proposal have the same conditional law on all four absolute orientations. Their mass ratio on a pair of interiors is $`w/\mathbb E_0w`$. Flipping one entire row interchanges $j$ and $k-j$, so $`\mathbb E_0w=2Z_k(t)/Z_k(1)`$ and $`\mathbb E_0 w^2=2Z_k(t^2)/Z_k(1)+2t^k`$. This gives the exact periodic moment

```math
 C_k=\frac{Z_k(1)\,[Z_k(t^2)+t^k Z_k(1)]}{2Z_k(t)^2}.
```

For column states $`a,b\in\{0,1\}^2`$, put $`T(s)_{ab}=t^{d_H(a,b)}s^{[b_1\ne b_2]}`$. The closing edge of each row gives $`Z_k(s)=\mathop{\mathrm{tr}}\nolimits T(s)^k`$. Write $A=1+t^2$ and $D=2t$. On vectors invariant under simultaneous bit complement, the two aligned/misaligned classes give the matrix

```math
 \begin{pmatrix}A&Ds\\D&As\end{pmatrix},\qquad
 r(s)=\frac{A(1+s)+\sqrt{A^2(1-s)^2+4D^2s}}{2}.
```

Its positive eigenvector lifts to a positive eigenvector of $T(s)$. All entries are positive for $`s>0`$, so $`Z_k(s)\sim r(s)^k`$. The missing two eigenvalues for the finite trace are $1-t^2$ and $s(1-t^2)$, from the differences of the two aligned and the two misaligned columns.

To prove strict growth put $`s=e^{2v}`$. Then $`r(e^{2v})=e^v[A\cosh v+\sqrt{D^2+A^2\sinh^2v}]`$. The logarithm $g(v)$ of the bracket satisfies

```math
 g'(v)=\frac{A\sinh v}{\sqrt{D^2+A^2\sinh^2 v}},\qquad
 g''(v)=\frac{AD^2\cosh v}{(D^2+A^2\sinh^2v)^{3/2}}>0 .
```

Consequently $`r(t^2)>t\,r(1)`$ since $g$ is even and strictly convex. This disposes of the $`t^k Z_k(1)`$ term. Strict midpoint convexity of $`x\mapsto\log r(e^x)`$ at $0$ and $`2\log t`$ gives

```math
 B(t)=\frac{r(1)r(t^2)}{r(t)^2}>1 .
```

The rate holds with $t$ fixed as $k$ grows. Both the strict inequality and the prefactor follow from the displayed two-state calculation. Strict log convexity of the spectral radius under diagonal scaling also has a general matrix theory. [Nussbaum, 1986](https://doi.org/10.1016/0024-3795(86)90233-8)

**A coupled sampler on the same ladder.** Use $T=T(t)$ to draw the first column $a$ with mass $`(T^k)_{aa}/Z_k(t)`$. From the current column $c$, with $`\ell`$ transitions left including the closure, give the next column $d$ weight $`T_{cd}(T^{\ell-1})_{da}`$. The successive ratios telescope to the exact active law on the entire word. There are four column states and $O(k)$ fixed-size matrix operations. For fixed rational odds, clearing denominators gives $O(k)$-bit integer weights and exact draws in expected polynomial bit time.

The reproducible check forms the target from the printed clauses, enumerates the four exact orientations from each pair of anchored row words, and checks every path probability of the coupled sampler. It exhausts 16,320 weighted words at $`3\le k\le6`$ and $`t\in\{1/8,1/4,1/2\}`$. At the smallest ladder and $t=1/4$, the direct moment is $16390483/14250625$. [Exact checker, DIMACS generator and coupled sampler](../../experiments/ladder_relative_orientations.py)

[Source line 2550](../../branches/sampler-counterexamples.md#L2550)

Let $`\pi`$ be the full positive ring law for the same ladder, using the square Margulis selector graph and the original fixed compiler inequalities. Let $Q$ draw the two relative row words independently from the exact isolated cycles at $`t=2\lambda/(1+\lambda^2)`$. It can use both rows and all clauses to choose **any** joint orientations and all other physical variables. It can also mix in the passive source product with one-bit odds $`\lambda`$. With $`\rho=b_+/b_-`$ the compiler's bridge ratio,

```math
                   C(\pi,Q)\ \ge\ \frac{\exp(2\lambda k)}{256\rho^8}.
```

The exponent is positive with $`\lambda`$ held fixed. The indexed input length is $`O(k\log k)`$, since all multiplicities and spacer lengths are fixed. The exact rate $B(t)$ above is for the isolated active law. [Physical ring, edge weights and selector inequalities](../../branches/interior-selector-marginal.md)

Use the event $E$ that every source bit is one, allowing all selector, gate, reward and ternary configurations. In each isolated row, the probability of a constant relative word is $`2/[(1+t)^k+(1-t)^k]`$. Event $E$ requires two such words regardless of the final orientations. Thus $`Q(E)\le 4(1+t)^{-2k}`$. The passive product satisfies this bound as well, since $`\lambda/(1+\lambda)\le1/(1+t)`$.

For the target, compare every full Boolean word to an active satisfying word, which has every private control true. Let $V$ be its number of body violations, $a$ the private repetitions per clause, and $`U_*`$ the integrated bridge factor of the reference. At most $aV+1$ private controls change, including the probe. The bridge deletion bound puts the integrated weight, after dropping its common scales, between $`\rho^{-2}U_*v^V`$ and $`\rho^2U_*u^V`$, where

```math
                 v=\lambda\rho^{-2a},\qquad u=\lambda\rho^{2a}.
```

The compiler gives $`\lambda\le2^{-96}`$ and $`\rho^{D_0}\le1.01`$ with $`M\le D_0 N`$ private edges and $N$ selectors. As the reward clauses alone use $aN$ edges, $`D_0\ge a`$. Consequently $`u\le2\lambda`$ and $`u-v\le\lambda/20`$.

Write $Z(u)$ for the full isolated Boolean partition at penalty $u$, and $`Z_b(u)`$ for its restriction to selectors all equal to $b$. At fixed nonselector bits, a connected minority component $S$ of a selector word costs at least $`J|\partial S|-5|S|`$ violations relative to its majority. This lower bound adds over distinct components. The compiler inequality $`Jh-5\ge1`$ for expansion $h$ makes the cost at least $`|S|`$. A singleton costs at least three. Indeed every selector vertex has degree at least four after loops are removed, and the origin has degree four, so $`h\le4`$ and $`J\ge2`$. For the degree lower bound, at least one of the two horizontal forward shifts is nonzero and has a nonloop inverse incidence, and the vertical shifts give two more incidences. Parallel edges retain their multiplicities.

There are at most $`64^{j-1}`$ connected sets of size $j$ containing a given root, by recording a depth-first tree walk in the degree-eight selector graph. Sum the component weights, dropping the requirements that components be disjoint and nonadjacent. The product of one plus each weight is at most the exponential of their sum. Hence

```math
 Z(u)\le e^{N d(u)}[Z_0(u)+Z_1(u)],\qquad
 d(u)=u^3+\frac{64u^2}{1-64u}\le129u^2 .
```

Charging the singleton at its actual cost makes the correction quadratic in the penalty. At most $2N$ nonselector bits can be nonzero in the passive branch, with at least one separate violation each, so $`Z_0(u)\le(1+u)^{2N}\le2^N\le Z_1(u)`$.

Set $`\Phi(z)=(1+z)(1+z^2)`$ and $`t_z=2z/(1+z^2)`$. Summing the private gates gives $`\Phi(z)`$ per agreeing edge and $`\Phi(z)t_z`$ per disagreeing edge. The homogeneous active contribution at the single all-ones source is $`2^N\Phi(z)^{3k}`$. Summed over all sources it is $`2^N\Phi(z)^{3k}L_k(t_z)`$, where $`L_k(y)=\sum_x y^{h(x)+j(x)}`$ uses the same odds on rails and rungs. The preceding bounds on the numerator and denominator give

```math
 \pi(E)\ \ge\ \frac{e^{-N d(u)}}{2\rho^4 L_k(t_u)}
                   \left(\frac{\Phi(v)}{\Phi(u)}\right)^{3k}.
```

For $`0\lt y\le1/8`$, the periodic transfer gives $`L_k(y)\le4(1+2y^2)^k`$. Indeed with $`A_y=1+y^2`$ the Perron root $r$ satisfies $`(r-A_y)(r-A_y y)=4y^3`$, so $`r-A_y\le4y^3/[A_y(1-y)]\le y^2`$. Since $`t_u\le2u`$, this bounds $`L_k(t_u)`$ by $`4\exp(8ku^2)`$. Also $`(\log\Phi)'(z)\le2`$ on $`[0,u]`$ and $`N=\lceil\sqrt{8k}\rceil^2\le16k`$. The total cost per rung in the last probability bound is at most

```math
 (16\cdot129+8)u^2+6(u-v)
 \ \le\ 8288\lambda^2+3\lambda/10\ <\ \lambda/2 .
```

Thus $`\pi(E)\ge e^{-\lambda k/2}/(8\rho^4)`$. Cauchy–Schwarz on $E$ gives $`C(\pi,Q)\ge\pi(E)^2/Q(E)`$, and $`\log(1+t)\ge t/(1+t)=2\lambda/(1+\lambda)^2\ge3\lambda/2`$ proves the claim. Extending the coupled four-state draw to the full law requires accounting for the source reweighting from the selectors and bridges.

[Source line 2590](../../branches/sampler-counterexamples.md#L2590)

Let $`\pi`$ be the full positive spin law on the periodic $`2\times k`$ equality ladder with its square Margulis graph of $`N=\lceil\sqrt{8k}\rceil^2`$ selectors. In each component of a proposal $Q$, draw any law on the original source word $x$. Given $x$, draw selectors independently with arbitrary probabilities depending on the clauses, site and $x$. The completion on private gates, rewards and physical spins is unrestricted. For a mixture of $R$ components,

```math
 C(\pi,Q)\ \ge\ \frac{(1-\eta^2/9)^{-N/72}}{R},\qquad
 \eta=\tfrac14(341/342)^{2D_1},\quad D_1=a(5+2J\Delta)+1 .
```

Here $`a,J,\Delta=8`$ denote the fixed body repetition, selector coupling multiplicity and selector degree bound, respectively. In particular, choosing either phase, sampling its exact source law, flipping each selector at any common odds $r(k)$ and refreshing every remaining variable gives exponential full relative second moment. There are two components. The rate can be small at the compiler strengths, but it is constant in $k$. The printed bit length is $`O(k\log k)`$. [Four-state source sampler](../../branches/sampler-counterexamples.md#exact-relative-orientation-on-a-periodic-equality-ladder) · [Physical factors and compiler constants](../../branches/interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

Choose a selector edge, delete both endpoints and their neighbors, and continue until there are no edges. Every selector has degree between four and eight after removing loops, counting parallel edges. There are at least $2N$ edges, and a step deletes at most $`2(\Delta+1)\Delta=144`$. This gives an induced matching of $`s\ge N/72`$ vertex pairs. All parallel edges inside a selected pair count toward its coupling.

Expose the whole source $x$ and the selectors outside these pairs. Then expose the pairs in any fixed order. Consider the current pair $i,j$ after any such prefix. Every neighboring selector outside the pair is already fixed. The physical conditional still sums future pairs, private Boolean variables and ternary spins. We show that its four probabilities $`p_{bc}`$ obey

```math
 p_{bc}\ge\eta,\qquad \frac{p_{00}p_{11}}{p_{01}p_{10}}\ge2 .
```

For the first inequality, temporarily fix all variables except these two selector bits. Changing their joint value can affect at most $`2D_1`$ private factors. Each factor takes values 341 and 342, so the largest cell weight is at most $`(342/341)^{2D_1}`$ times the smallest. This gives the floor for the conditional table. Averaging these conditional probabilities over the still unobserved variables preserves it.

For the odds ratio, include every private edge whose control reads $i,j$ or their local reward or gate bits. The final clause containing a private gate bit must also be included when it omits the selector. Per site there are at most six work clauses, including its reward, and at most $`2J\Delta`$ equality clauses. Including the probe, the two sites therefore need at most $`2(D_1+a)`$ private edges. Integrate the spacer interiors and replace the normalized bridge factors incident on these private edges by one. This removes $`d\le4(D_1+a)\le8D_1`$ bridges. In the resulting model the integrated weights of the four cells have the form

```math
                       K f_i(b) f_j(c)\lambda^{Jm[b\ne c]},
```

where $`m\ge1`$ is the edge multiplicity of $ij$ and $`\lambda`$ is the isolated body penalty. Indeed each interior private edge now sums to its isolated normalizer. All its work and reward clauses sum independently at their own site once $x$ is fixed. Equalities to exterior selectors give unary factors. The only two-site factors are the equalities inside the pair. The remaining sum $K$ is common to all four choices even when it includes every future pair.

Restoring the bridges multiplies each unnormalized cell by a number in $`[b_-^d,b_+^d]`$, since their normalized weights lie pointwise in $`[b_-,b_+]`$. Thus the restored odds ratio is at least $`\lambda^{-2Jm}\rho^{-2d}`$, where $`\rho=b_+/b_-`$. The compiler gives $`\rho^{2D_1}\le2`$ and $`\lambda\le2^{-96}`$. Hence $`\rho^{2d}\le2^8`$ and the ratio exceeds two. This bound only charges the bridges at the pair under inspection. It holds uniformly at every prefix of the actual physical law. [Normalized bridges](../../branches/interior-selector-marginal.md#is-bridge-controlled-edges-on-a-single-positive-ring)

Form the $`2\times2`$ matrix $`S_{bc}=\sqrt{p_{bc}}`$. Its Frobenius norm is one, and the two inequalities give $`\det S\ge(\sqrt2-1)\sqrt{p_{01}p_{10}}\ge\eta/3`$. Its largest singular value is at most $`\sqrt{1-\eta^2/9}`$, since the squared singular values sum to one and multiply to $`(\det S)^2`$. The affinity with any product probability table is the bilinear form of $S$ at the two unit vectors of square-root probabilities. It is therefore at most that largest singular value. Under a single proposal component, the conditional pair table at every prefix is a product. Summing the joint affinity backwards over the $s$ pairs gives $`H(\pi_{\rm obs},Q_{j,\rm obs})\le(1-\eta^2/9)^{s/2}`$ on the observed source and selectors. The affinity on the initially exposed variables is at most one. Summing over components costs at most $`\sum_j\sqrt{w_j}\le\sqrt R`$. Projection and the order-two inequality $`C\ge1/H^2`$ prove the claim, including proposals that omit a positive physical atom. [Finite affinity transfer](../../branches/sampler-counterexamples.md#independent-check-of-the-conditional-triple-transfer)

**A coupled selector update.** Given the current source, ternary spins and exterior selectors, enumerate the four values of each pair, summing its local private gate and reward bits. With the ternary spins fixed the private edges are ordinary clause factors, so the pairs of an induced matching are conditionally independent of one another. This draws all those pairs from their exact physical conditional in $O(N)$ local work at fixed strengths. A sampling guarantee from an explicit initial law still needs the cost of coupling different matchings and refreshing the exterior.

[Source line 2623](../../branches/sampler-counterexamples.md#L2623)

On the same fixed-strength physical ladder, allow each proposal component to sample an **arbitrary joint law within each block** of its selector partition, independently across blocks given the original source $x$. The partition and each block law may depend on $x$ and all clauses. Let $s$ bound the largest block in every component and let $`\delta=\eta^2/9>0`$ be the constant from the preceding pair proof. For $R$ components,

```math
             C(\pi,Q)\ \ge\ \frac{(1-\delta)^{-\min(N/2,N-s)/320}}{R}.
```

In particular, for polynomial $R$, polynomial full relative second moment requires some component to allow a block containing all but $`O(\log N)`$ selectors. Blocks of size $N/2$, even with arbitrary dependencies inside each block, already incur exponential cost. The lower bound allows any source draw and any physical conditional completion. [Two-site estimate at the fixed physical strengths](../../branches/sampler-counterexamples.md#independent-selector-defects-after-exact-ladder-sampling)

Fix $x$ and a component's partition. Let $e$ be its number of crossing selector edges, counted with multiplicity. Summing the expansion bound $`|\partial B|\ge h\min(|B|,N-|B|)`$ over blocks counts each crossing twice. The square Margulis graph has $`h=(8-5\sqrt2)/2>9/20`$. If every block has size at most $N/2$, the sum of the minima is $N$. If one block has size $`g>N/2`$, that sum is $2(N-g)$. Hence $`e\ge h\min(N/2,N-s)`$. Choose only crossing edges, each time removing the endpoints and their neighbors in the whole selector graph. A choice consumes at most 144 crossing edges, leaving an induced matching of size at least $e/144$. Requiring all endpoint blocks to be distinct is also possible by additionally discarding edges incident to both entire blocks at each step. This weaker packing retains at least $e/(144+16s)$ pairs. [Graph construction and spectral estimate](https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html)

For the larger packing, a block can occur in many pairs. Expose $x$, all selectors outside the matching, then the selected pairs in order. At every prefix of positive proposal probability the pins are coordinate restrictions on individual blocks. Summing future coordinates inside each block preserves the product across blocks. The current pair therefore has independent endpoints under this component, even when earlier endpoints belong to the very same blocks. Under the physical target its conditional squared affinity with a product is at most $`1-\delta`$ by the local bridge deletion and finite-energy argument. Backward summation over the pairs bounds the component affinity by $`(1-\delta)^{e/288}`$ at this $x$. For component-specific or source-dependent partitions, perform this estimate before summing over $x$ and mixing components. The initially exposed variables have affinity at most one. The square-root mixture bound and $`h/144>1/320`$ give the claimed full moment. A zero-probability proposal prefix contributes zero to affinity.

**Cost above the size threshold.** Suppose one block $G$ contains $N-m$ selectors. Given $x$, draw $`t_G`$ from $`\pi(t_G\mid x)`$ and the other $m$ bits independently fair. Choose every remaining variable from its true physical conditional given $x,t$. This law can use the ticket's prescribed phase-dependent source draws by using the same selector kernel in each phase. Writing $`q_X`$ for the resulting source marginal,

```math
                 C(\pi_X,q_X)\ \le\ C(\pi,Q)\ \le\ 2^m C(\pi_X,q_X).
```

Indeed the conditional selector likelihood ratio is $`2^m\pi(t_{G^c}\mid x,t_G)\le2^m`$, whose first moment under the conditional target is its relative second moment. The subsequent physical conditionals cancel. Thus $`m=O(\log N)`$ suffices for polynomial *additional selector cost* if the indicated giant-block marginal can be used. Constructing that marginal efficiently and controlling $`C(\pi_X,q_X)`$ remain requirements for an executable full-law sampler.

[Source line 2645](../../branches/sampler-counterexamples.md#L2645)

Let $`\mu(y)\propto t^{E(y)}`$ be the homogeneous active law on the periodic $`2\times k`$ equality ladder, $`k\ge3`$, for any fixed $`0\lt t<1`$. One Swendsen–Wang sweep retains each agreeing edge independently with probability $1-t$ and gives each retained component an independent fair spin. For a constant $`c_t`$ and **every** starting word $x$, the law $`Q_s`$ after $`s\ge 2\lceil c_t\log(2k)\rceil`$ sweeps satisfies

```math
        Q_s(y)\ge \tfrac12\mu(y)\quad\text{for every }y,\qquad
        1\le C(\mu,Q_s)\le2 .
```

At fixed rational $t$, the proposal density for $`s=O(\log k)`$ is exactly computable in polynomial time. This includes the requested $t=1/3$ and monochromatic start. The statement concerns active source words. The fixed-strength physical selector obstruction still applies if the subsequent selector draw is a block product. [Four-state exact active sampler](../../branches/sampler-counterexamples.md#exact-relative-orientation-on-a-periodic-equality-ladder) · [Physical completion](../../branches/sampler-counterexamples.md#how-large-a-selector-block-must-be)

**Influence under arbitrary spin pins.** Cut the cycle at column zero and fix its two-bit value. This gives an interval with that value at its left and right boundaries. Allow the two boundary values to vary separately for the comparison. Add any desired spin pins inside the interval. Given the preceding column $a$, the conditional law at the next column $b$ has the form

```math
        K_j(a,b)=\frac{t^{d_H(a,b)}h_j(b)}
                       {\sum_c t^{d_H(a,c)}h_j(c)} .
```

Here $`h_j`$ includes the rung, its pins and the partition of the remaining interval with the right boundary fixed. It is nonnegative and its sum is positive. Since $`t^2\le t^{d_H(a,b)}\le1`$, every row contains at least $t^2$ times the same probability law $`h_j/\sum h_j`$. Coupling chains started at two left boundary values therefore bounds their total variation at column $j$ by $`\alpha^j`$, $`\alpha=1-t^2`$. Applying the same argument from the right and changing the two boundaries in sequence gives $`\alpha^j+\alpha^{k-j}`$ when both values at the cut change.

For a single source site $u$ in column zero, the measures with and without an extra pin at $u$ are mixtures over possible values of the entire cut column. The bound between every pair of fixed columns therefore bounds their marginal difference at each remote site. In the influence matrix indexed by (site, spin value), summing the two absolute entries for a remote site gives twice its binary total variation. There are two sites in every remote column and at most one other site in column zero. The absolute row sum is bounded uniformly after all prior pins by

```math
              \eta=2+8\frac{\alpha}{1-\alpha}.
```

This bounds the largest eigenvalue and proves spectral independence. The full-neighbor conditional probability of either value is at least $b=t^3/(1+t^3)$ by degree three. Averaging gives the same marginal bound under partial pinnings. The ferromagnetic Ising case of the spectral-independence mixing theorem of Blanca, Caputo, Chen, Parisi, Štefankovič and Vigoda now bounds the worst-start total-variation mixing time at tolerance $1/4$ by $`r=\lceil c_t\log(2k)\rceil`$. The constants depend only on $`b,\eta`$ and the degree. [Theorem 1.5 in the SODA paper](https://par.nsf.gov/servlets/purl/10385460) · [Theorem 1.8 in the full version](https://arxiv.org/pdf/2103.07459#page=7)

**Pointwise domination after two mixing intervals.** The spin transition $K$ is reversible because spins and retained bonds are updated from the two conditionals of their joint Gibbs law. For each start $x$ and endpoint $y$,

```math
     \frac{K^{2r}(x,y)}{\mu(y)}
       =\sum_z\frac{K^r(x,z)K^r(y,z)}{\mu(z)} .
```

Clip both midpoint density ratios $`K^r(v,z)/\mu(z)`$ to at most one. Each clipped ratio has expectation at least $3/4$ under $`\mu`$, since the removed excess equals its total-variation distance from $`\mu`$. The product of two numbers in $`[0,1]`$ is at least their sum minus one, giving $`K^{2r}(x,y)\ge\mu(y)/2`$. Stationarity preserves this bound at all later times. Integrating $`\mu/Q_s\le2`$ against $`\mu`$ gives the moment bound.

**Evaluating the output density.** Sum over the intermediate spin words and one retained bond set for each sweep. At a particular sweep a bond must join equal old spins to be retained, and a retained bond also requires equal new spins. An eligible retained edge has weight $1-t$, an omitted old agreement has weight $t$, and an old disagreement is always omitted at weight one. Charge $1/2$ for each retained component, counting isolated vertices. The resulting joint weight is exactly the probability of the specified spin and bond history.

Scan one spatial column at a time through all $s$ layers. Keep the first and current two-spin columns at each time for the closing rails. In each bond layer separately keep the connectivity partition of at most four boundary vertices. Choose the next intermediate spins and bonds, merge endpoints, and charge every component when its last boundary vertex is forgotten. Join the final rails to the stored first column and charge all remaining components. No retained bond joins different time layers, so their partitions use at most $15^s$ combined possibilities. The spin records and transition choices also have size $`\exp(O(s))`$. The sum uses $`k\exp(O(s))`$ arithmetic operations. For fixed $t=a/d$ every completed path weight has denominator dividing $`d^{3ks}2^{2ks}`$, and the partial sums also have $O(ks)$ bits because only $`\exp(O(ks))`$ histories occur. Together with the four-state normalizer, this yields an evaluable rejection sampler for $`\mu`$ with expected at most two trials at the proved sweep count.

At $t=1/3$ the exact three-rung chain first reaches worst-start distance $1/4$ or less after three sweeps. At six sweeps the zero-start relative moment is $1.00019002$ to eight decimal places, and all 4,096 start/end pairs obey the pointwise bound. Direct bond enumeration agrees with 71 one-sweep, 13 two-sweep and one three-sweep density on three and four rungs. The pinned transfer passes 2,544 comparisons through 33 rungs. The sharp minimum number of sweeps for polynomial importance moment on long ladders remains open. [Exact evaluator and tests](../../experiments/ladder_cluster_burn_in.py)

[Source line 2682](../../branches/sampler-counterexamples.md#L2682)

**Theorem.** Use the same two $m=s^2$ vertex expanders, $`8\mid s`$, joined by $b=m/64$ matching edges. Write $n=2m$ and let $`\pi`$ be the full physical ring law at the original fixed strengths. For a source word $x$ let $E(x)$ count disagreeing edges with multiplicity. The homogeneous active source law is $`\mu(x)=w(x)/W`$ with $`w(x)=t^{E(x)}`$ and $`W=\sum_x w(x)`$. Start at either global satisfying word. Take at most $T$ steps of Markov kernels on the source, each preserving $`\mu`$. Every transition may change up to $7m/8$ bits **in each region**, at arbitrary locations. The formula, the initial solution and independent random coins may specify the whole sequence of kernels. State-dependent block selection is covered whenever the resulting transition kernel preserves $`\mu`$. A run may report any state it visited, including one chosen by bounded stopping. Allow any mixture of these proposals and the passive product law with one-bit odds $`\lambda`$, followed by any conditional completion to the physical variables. Then

```math
 C(\pi,Q)=\sum_\omega\frac{\pi(\omega)^2}{Q(\omega)}
 \ \ge\ \frac{2^{n/4}}{200(T+1)} .
```

This includes nonreversible kernels, repeated deterministic scans and exact block heat baths. A polynomial number of updates gives an exponential bound in the number of source bits. The source and fixed-strength compiler have $O(n)$ factors and $`O(n\log n)`$ indexed bit length. The argument uses the probability of one source word after summing all its physical extensions. [Source and compiler parameters](../../branches/sampler-counterexamples.md#one-color-sweep-misses-opposite-phases-in-two-connected-regions)

[Source line 2693](../../branches/sampler-counterexamples.md#L2693)

Let $`x_*`$ be zero on the left and one on the right. Starting at either global solution, one particular region must go from zero to $m$ changed bits to reach $`x_*`$. Put $k=m/16$. A path must visit the layer $`\mathcal L`$ where the number of changed bits in that region is between $k$ and $m-k$, inclusive. Jumping from below to above this interval would change more than $m-2k=7m/8$ bits in one region.

At the initial word $a$ we have $w(a)=1$, so the point mass at $a$ is bounded pointwise by $w$. Invariance gives $`wK_i=w`$. By induction the law at each of the $T+1$ times is bounded pointwise by $w$, even when the kernels differ. Thus the probability of ever visiting $`\mathcal L`$ is at most $`(T+1)\sum_{x\in\mathcal L} w(x)`$. This also bounds the probability of reporting $`x_*`$. One may condition on the initial solution and the independent choice of schedule before applying the inequality.

In an individual region a set of size $j$ has at least $e(j)=(9/10)j(1-j/m)$ boundary edges. Indeed the spectral estimate on the centered set indicator gives the coefficient $`8-5\sqrt2>9/10`$. Deleting loops preserves these cuts. For the minority size $`j\le m/2`$ this gives $`e(j)\ge9j/20`$. Write $`a_t=1+t^{9/20}`$. Summing by minority sizes, with two possible majority bits, bounds each isolated regional partition by $`2a_t^m`$. Omitting the matching penalties gives $`W\le4a_t^n`$. [Formalized Margulis–Gabber–Galil spectral estimate](https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html)

The layer has minority size $`j\ge k`$ in the specified region. Here $e(k)=27m/512$ and

```math
 e(j)-e(k)=\tfrac9{10}(j-k)(1-(j+k)/m)\ \ge\ \tfrac{63}{160}(j-k).
```

The inequality $`\binom m{k+u}\le16^u\binom mk`$ and $`16t^{63/160}<1/2`$ bound the tail by a geometric series. Also $`\binom mk\le(16e)^{m/16}<2^{3m/8}`$, with $e$ here denoting Euler's number. Counting both majority orientations in each region gives

```math
 \sum_{x\in\mathcal L} w(x)
 \ \le\ 8a_t^m\,2^{3m/8}\,t^{27m/512}.
```

The passive component reports $`x_*`$ with probability at most $`\lambda^m\le t^m`$, also below this bound. The hit estimate therefore holds after arbitrary mixing.

[Source line 2716](../../branches/sampler-counterexamples.md#L2716)

Divide isolated homogeneous weights by the active weight $`2^N A^{|E(G)|}`$ of the all-zero source word. The active weight of $x$ is now $w(x)$. Its passive weight is $`p(x)=((1+\lambda)/2)^N\lambda^{|x|}`$, where $`|x|`$ is its number of ones. This follows by summing the paired clause gates, the $N$ reward bits and the source pins. Since $`n\le N`$ and $`(1+\lambda)^2<2`$, we have $`\sum_xp(x)\le1`$. The bridge and selector comparison costs at most $`R^{16n}`$ with $R=40501/40000$. For a lower bound use the homogeneous active numerator and both majority sectors in the denominator. For an upper bound use both majority sectors in the numerator and the all-zero homogeneous active contribution in the denominator. As $`p(x_*)\le\lambda^m\le t^b`$, this gives

```math
 \frac{t^b}{5R^{16n}a_t^n}\ \le\ \pi(X=x_*)\ \le\ 2R^{16n}t^b .
```

[Source line 2724](../../branches/sampler-counterexamples.md#L2724)

Cauchy–Schwarz on this one event yields $`C\ge\pi(X=x_*)^2/Q(X=x_*)`$, with infinite second moment if the proposal misses it. Substitution gives

```math
 C\ \ge\ \frac1{200(T+1)}
 \left(\frac{t^{-11/512}}{2^{3/8}R^{64}a_t^5}\right)^m .
```

Here $27m/512-2b=11m/512$. The fixed bound $`t\le2^{-95}`$ gives $`a_t\le1+2^{-42}`$. The exact rational inequalities $`R^{2048}<2^{37}`$ and $`(1+2^{-42})^{2560}<2`$ put the base above $`2^{1/2}`$, proving the theorem. The argument concerns the full importance weights. Estimating a single named physical observable has a separate accuracy criterion.

[Source line 2735](../../branches/sampler-counterexamples.md#L2735)

Let $X$ be the source word, $`\pi_X`$ its full physical marginal, $n=2m$ and $b=m/64$. Start at either monochromatic solution on the two joined Margulis expanders. In one Swendsen–Wang sweep retain each agreeing edge independently with probability $1-t$, then give each connected component a fair independent spin. The resulting source law $Q$ is identical from either start. Write $d(x)$ for the number of disagreeing edges of a proposed final word, with multiplicity, and $`G_x`$ for the spanning subgraph of its agreeing edges. [Source and fixed parameters](../../branches/sampler-counterexamples.md#one-color-sweep-misses-opposite-phases-in-two-connected-regions) · [Swendsen and Wang](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.58.86)

All $d(x)$ disagreement bonds must close. Conditional on this, percolation on $`G_x`$ is independent at retention $1-t$, and every surviving cluster has exactly one required spin. With $K$ the number of surviving clusters and $c(x)$ the number of components of $`G_x`$ before bond deletion,

```math
 Q(x)=t^{d(x)}\,\mathbb E_{G_x}2^{-K}
 \ \ge\ t^{d(x)}2^{-c(x)}(1-t/2)^{n-c(x)} .
```

For the inequality, retain only a spanning forest of $`G_x`$. Its cluster count is $`c(x)+\mathop{\mathrm{Bin}}\nolimits(n-c(x),t)`$. Extra retained edges can only join components. Also $`c(x)\le d(x)+1`$ by connectivity of the original graph.

Let $`x_*`$ be zero on one region and one on the other. The two internal percolations are independent once the joining bonds close. If $`K_m`$ is the percolation cluster count of one isolated region, including isolated vertices,

```math
 Q(x_*)=t^b(\mathbb E2^{-K_m})^2,\qquad
 \tfrac14 t^b(1-t/2)^{2m-2}\le Q(x_*)\le\tfrac14 t^b .
```

Using the physical upper bound $`\pi_X(x_*)\le2R^{16n}t^b`$, $R=40501/40000$, gives

```math
   \frac{\pi_X(x_*)^2}{Q(x_*)}
    \le16R^{64m}t^b(1-t/2)^{-(2m-2)}
    \le16\,2^{-5m/16}.
```

Indeed $`R^{2048}<2^{37}`$, $`t\le2^{-95}`$, and Bernoulli's inequality gives $`(1-t/2)^{2048}>1/2`$. [Physical upper and lower comparisons](../../branches/sampler-counterexamples.md#the-mixed-word-in-the-full-physical-law)

The entire Hamming ball $`D=\{x:d_H(x,x_*)\le m/128\}`$ has small projected contribution. If $`r\le m/128`$ spins change, at most $r$ matching disagreements disappear. The internal cuts add at least $7r/8$ by applying the regional bound $(9/10)j(1-j/m)$ to the changed sites in each region. Thus $`d(x)\ge b-r/8\ge15m/1024`$. Conversely $`d(x)\le b+9r\le m-r\le |x|`$, so the homogeneous passive weight $`p(x)=((1+\lambda)/2)^N\lambda^{|x|}`$ is at most $`t^{d(x)}`$. The physical numerator comparison at each word now gives $`\pi_X(x)\le2R^{16n}t^{d(x)}`$. Using $`c(x)\le d(x)+1`$ and $`|D|\le(256e)^{m/128}<2^{10m/128}`$,

```math
  \sum_{x\in D}\frac{\pi_X(x)^2}{Q(x)}
  \le 8 |D| R^{64m}(1-t/2)^{-2m}(2t)^{15m/1024}
  \le 8\,2^{-m/8}.
```

The last exponent uses $`94\cdot15/1024-37/32-1/1024-10/128>1/8`$. This controls a contribution to the *source* moment. A conditional completion can have further costs inside individual source fibers.

A different word gives an exponential lower bound on the *full* physical moment of the pure sweep. In both regions take $`z_{ij}=i+j\bmod 2`$. Each torus has even side. Its two odd forward shears cross this cut at every vertex, the two even shears preserve parity, and matching endpoints agree across regions. Thus $`|z|=n/2`$ and $d(z)=2n$. Keeping the homogeneous passive numerator in the physical comparison yields

```math
  \pi_X(z)\ge \frac{p(z)}{R^{16n}(W+\sum_xp(x))}
       \ge\frac{2^{-16n}\lambda^{n/2}}{5 B^n},\qquad
       B=R^{16}(1+t^{9/20}) .
```

Here $`N\le16n`$, $`W=\sum_x t^{d(x)}\le4(1+t^{9/20})^n`$ and $`\sum_xp(x)\le1`$. These are full physical partition bounds with the private gates, selector minorities and bridges included. Since $`Q(z)\le t^{2n}`$, every completion satisfies

```math
 C(\pi,Q_{\rm full})\ge \frac{\pi_X(z)^2}{Q(z)}
 \ge\frac1{25}\left(\frac{\lambda}{2^{32}B^2t^2}\right)^n
 \ge\frac{2^{61n}}{25}.
```

The last step uses $`t\le2\lambda`$, $`B^2<2`$ and $`\lambda\le2^{-96}`$. This bound extends to any fixed step of any sequence of kernels preserving the homogeneous active law $`\mu\propto t^{d(x)}`$ starting at either global solution. Indeed the initial point mass is dominated by the unnormalized stationary measure $`x\mapsto t^{d(x)}`$, so the domination persists after each transition. It also holds for the exact active equilibrium proposal. A run that reports any visited word in at most $T$ steps costs a factor $T+1$ in the lower bound by the union bound. Schedules chosen independently of the run, given the starting spin, and mixtures of these runs satisfy the same estimate.

If the proposal includes the exact passive product with weight $`\eta>0`$, it gives $z$ probability at least $`\eta\lambda^{n/2}/(1+\lambda)^n`$. Both homogeneous weights at $z$ are at most $`\lambda^{n/2}`$, so its individual contribution is at most $`4\eta^{-1}[R^{32}(1+\lambda)\sqrt\lambda]^n\le4\eta^{-1}2^{-47n}`$. The interior defect count below gives an exponential source-marginal moment bound for this mixture. The exact checker enumerates 1,152 source-word probabilities, verifies nine regional factorizations, checks the constants for both neighborhoods, and tests parity cuts on the indexed tori. [Reproducer](../../experiments/joined_expander_cluster_orientation.py)

[Source line 2783](../../branches/sampler-counterexamples.md#L2783)

At the original fixed strengths, any source mixture of one ordinary Swendsen–Wang sweep from either global solution and the exact passive product has full physical $`C\ge \exp(nt^8/3200)/36`$ for all sufficiently large $n=2m$. The completion on the other physical variables is arbitrary. At a vertex of degree $d$ with monochromatic neighbors the physical active-majority defect odds are within a factor $3/2$ of $t^d$, including after summing the gate bits and ternary spins. The sweep gives defect probability at most $t^d/2$, whereas the passive product gives at least $3t^d$. On nine color classes of unmatched vertices a conditional count of these defects separates the full physical marginal from either component. [Proof, constants and exact checks](../../branches/interior-defects-after-a-joined-cluster-sweep.md)

[Source line 2787](../../branches/sampler-counterexamples.md#L2787)

For the original fixed-strength joined expanders, an arbitrary mixture over common bond-closure probabilities for one aligned-start cluster sweep, including the passive source product, has full physical $`C\ge e^{\kappa(t)n}/4`$ eventually for a fixed $`\kappa(t)>0`$. On a star with a prescribed exterior the sweep has singleton defect odds exactly $z^8$, where $`z=\sigma/(2-\sigma)`$. Two commuting squares at a neighboring pair multiply the pair-defect odds by almost four when $z$ is small. The two odds cannot both match their physical bounds. A single observable counts the defects in a positive density of disjoint neighborhoods and works for every tuning. A local cycle-rank weight restores the exact active conditional odds on the designated patches. [Proof, constants and finite tests](../../branches/retuned-cluster-bonds-on-joined-expanders.md)

An exact active sampler corrects the global bonds after drawing the supplied edge-disjoint pieces independently with their cycle weights. Its mean trial count is at most $2^b$ for omitted cycle rank $b$. For bounded-size pieces and fixed strength the count is exponential in $b$, which is linear on the joined expanders. The active spin moment before rejection is at most $`(2^b+1)^2/(4\cdot2^b)`$. [Proof, scope and exact normalizer](../../branches/omitted-cycle-rank-and-exact-active-sampling.md)

[Source line 2793](../../branches/sampler-counterexamples.md#L2793)

On the same original-strength joined expanders, each component may now choose a separate independent closure probability for every edge. Four star products and four adjacent-pair bounds on a commuting square force all four square edge probabilities in the transformed percolation measure close to one whenever those tests pass. Changing the prescribed exterior of one star then nearly doubles its defect odds. Every component misses one of three conditional count tests on a positive density of patches. Intersecting the component tests retains physical mass for a subexponential library. More generally $`C_{\rm full}\ge c_0e^{\kappa(t)n}/(\sum_j\sqrt{w_j})^2`$, including passive mixing and arbitrary physical completion. An unrestricted random-cluster label can sample the exact active law. [Proof and exact controls](../../branches/edge-specific-bonds-on-joined-expanders.md)

The component-specific events also charge arbitrary joint bond laws. For a physical moment budget $`B\le e^{c_t n}`$, the Shannon entropy of a discrete seed plus the mean conditional bond total correlation, weighted by use of the bond branch, is $`\Omega_t(n/B)`$. One may average all internal randomness into a single joint bond mask. A rare exact random-cluster draw attains the order $n/B$ for the homogeneous active source. [Information lower bound and active construction](../../branches/correlated-bonds-on-joined-expanders.md)

[Source line 2799](../../branches/sampler-counterexamples.md#L2799)

There is an explicit test of the move-size assumption. In region $B$ hold out a nonempty proper set $S$ of unmatched vertices, with $`c=|\partial S|`$ edges incident to exactly one site in $S$. Use a Metropolis flip of $`B\setminus S`$ followed by a Metropolis flip of $S$. A flip taking $z$ to $z'$ has acceptance $`t^{[E(z')-E(z)]_+}`$, where $`[v]_+=\max(0,v)`$. Each step preserves $`\mu`$ by detailed balance. For any start $x$, write $u$ for the intermediate word if the first flip succeeds and $y$ for $x$ with all of $B$ flipped. Then $`|E(u)-E(y)|\le c`$. The total uphill energy along $x,u,y$ is at most $`[E(y)-E(x)]_++c`$. Both flips therefore succeed with probability at least $`t^c\min(1,w(y)/w(x))`$.

Make this pair lazy by returning the initial word with probability $1/2$. From every $x$ its transition law dominates $t^c/2$ times the exact heat bath on $`\{x,y\}`$. The diagonal follows from laziness, and the flipped heat-bath probability is $w(y)/(w(x)+w(y))$. A logarithmic boundary $c$ costs only a polynomial factor in the relative second moment of **one** such orientation update at fixed $t$. For an evaluable input proposal, its output density takes at most four predecessor evaluations. Sampling the regional interiors and completing the physical law remain separate requirements.

For a finite-density test, take $`\ell=\lfloor m/4096\rfloor\ge1`$ unmatched sites for $S$. Starting at all zero, the successive cut energies on acceptance are $0,b+c,b$, with $`c\le8\ell`$. Mix the nonlazy pair and the full-support passive product equally. Its source marginal $Q'$ puts at least $`t^{b+c}/2`$ on $`x_*`$. The upper physical bound just proved gives

```math
 \frac{\pi(X=x_*)^2}{Q'(X=x_*)}
 \ \le\ 8R^{64m}t^{b-c}
 \ \le\ 8R^{64m}t^{7m/512}
 \ <\ 8\,2^{-m/8}.
```

[Source line 2814](../../branches/sampler-counterexamples.md#L2814)

The checker verifies the cut inequality on 66,064 subsets, follows twelve exact block heat baths from each start on two four-site tori, and checks the split transition on all 256 source words there. On the actual family, regions of size 4,096 and 16,384 have intermediate and final cut sizes $(70,64)$ and $(274,256)$ for its selected held sets. The same checker verifies both exponent comparisons with integer arithmetic. [Reproducer](../../experiments/regional_dynamics_barrier.py)

[Source line 2821](../../branches/sampler-counterexamples.md#L2821)

Write $`\pi_X`$ for the physical source marginal on the joined expanders, $n=2m$, $R=40501/40000$, $`B=R^{16}(1+t^{9/20})`$ and $`L=(1+\lambda)/\lambda`$. For the equal mixture $Q'$ of the two-step update from zero and the passive product specified above,

```math
       \frac{2}{25}\left(\frac{L}{B^2}\right)^n
       \ \le\ C(\pi_X,Q')\ \le\ 2L^n.
```

More generally, consider any mixture with the same passive product in which **every active output has at least one monochromatic region**. Active runs may start from either phase, choose either region, randomize the held set and use any updates inside the chosen region. At the original fixed strengths and every size of the published test, $`n\ge8192`$, the source and every physical completion satisfy

```math
             C(\pi,Q)\ \ge\ C(\pi_X,Q_X)\space
             \ge\ \frac{\lambda^2 t^{32}}{25}\left(\frac{L}{B^2}\right)^n
             \ \ge\ \frac{2^{94n}}{25}.
```

To transfer the source weights, let $`P=\sum_x p(x)\le1`$ be the homogeneous passive partition in the active normalization. Keeping the homogeneous active numerator for any $x$ and bounding the entire physical denominator as in the mixed-word calculation gives

```math
   \pi_X(x)\ \ge\ \frac{w(x)}{R^{16n}(W+P)}
               \ \ge\ \frac{t^{E(x)}}{5B^n}.
```

The second inequality uses $`W\le4(1+t^{9/20})^n`$. All selector, gate and physical spin extensions are included in this bound. [Physical partition comparison](../../branches/sampler-counterexamples.md#the-mixed-word-in-the-full-physical-law)

From the zero start, the untouched region stays zero, so only the passive half supplies the all-ones word. Its proposal probability is $`L^{-n}/2`$ and its active energy is zero. Its single contribution gives the first lower bound. Every word has passive probability at least $`L^{-n}`$, and $`\sum_x\pi_X(x)^2\le1`$ gives the upper bound.

For the larger class, take all ones except at one unmatched site of each region. Both regions now contain both bits. Each zero has at most eight incident edges, so $`E(x)\le16`$. Only the passive part can supply the word, with probability at most $`\lambda^{-2}L^{-n}`$. The preceding physical bound and Cauchy–Schwarz give the second display, including infinite cost if the proposal omits the word. For the numerical exponent, $`t=2\lambda/(1+\lambda^2)\ge\lambda`$, $`\lambda\le2^{-96}`$ and $`B^2\le R^{32}(1+2^{-42})^2<2`$. Thus the bound is at least $`2^{96(n-34)-n}/25`$.

An event with many thermally populated words also detects the failure. Let $D$ consist of sources with at least $n/2$ ones and both bit values present in each region. Under the normalized active law $`\mu=w/W`$, complement symmetry gives probability at least $1/2$ to the weight condition. The maximum degree is nine, so either value of any bit has probability at least $`\theta=t^9/(1+t^9)`$ conditional on every other bit, hence also on any prefix. Sequential exposure bounds the probability of either region being monochromatic by $`4(1-\theta)^m`$ in total. Consequently $`\mu(D)\ge1/2-4(1-\theta)^m`$. Since $`W\ge2`$ and $`P\le1`$, the physical comparison gives $`\pi_X(D)\ge R^{-16n}/6`$ for all sufficiently large $m$ at fixed strengths. The active proposal gives $D$ zero mass and the passive probability is at most $`2^n\lambda^{n/2}`$. This event alone gives full $`C\ge 2^{46n}/36`$ eventually. Updates that generate defects in both regions fall outside this support obstruction.

[All notes](README.md) · [Full source](../../branches/sampler-counterexamples.md) · [Part 1](sampler-counterexamples-1.md) · [Part 2](sampler-counterexamples-2.md) · [Part 3](sampler-counterexamples-3.md) · **Part 4**
