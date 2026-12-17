# When four parity answers force the real pair only at exact consistency

December 17, 2026. BIAS, family 947, r1880. A test on the [prescribed advantage at the true address](../metrics/2026-12-17-rp-gap.md#the-exact-comparison).

**The exact linear relaxation works. Its precision is a problem.** Use a table for every four binary parities of the printed positions. Exact agreement on overlaps, the parity identities and zero mass on each forbidden triple already force support on the genuine solutions when agreement includes every parity in the spans. This includes the signs and the private clauses. The number of tables is exponential.

On certain genuine instances even much larger tables can be made consistent to error $`o(\sqrt{k}/m)`$ simultaneously, while paying only the known small constant on **every** corrected parity. Each table can drop every outcome refuted by binary polynomial calculus through degree $`\Omega(m^{1/6})`$. The entire family comes within the stated error of projections of one distribution on pairs. The comparison pairs meet the public distance and endpoint checks, clamp the outer guard to its correct value and violate just one old clause. Which clause varies. This is a bound on one approach to certifying the advantage. It leaves exact algorithms, substantially finer precision and direct verified search open.

## An exact program on the actual words

Order the two words randomly or keep either order. Treat their concatenation as a binary string $w$ of length $n$ here. A parity is specified by its entire mask. For each binary subspace of masks of rank at most four give a distribution on linear functionals on that space. Require nonnegativity, agreement of all shared marginals and the additive relations on each table. Require zero mass on violations of any clause in either copy.

To exclude the two equal-word cases without knowing a differing index, guess a position and impose opposite values on the two copies there by unary constraints. Try both orders. Alternatively use a chain of complete Boolean gates for inequality and include the auxiliary sites among the $n$ positions. In that case there are still just two ordered solutions since gate extensions are unique. Each constraint has width at most three.

Let $`c_a`$ be the mean sign at mask $a$. Form the signed measure
```math
 \mu(w)=2^{-n}\sum_a c_a(-1)^{a\cdot w}.
```

Its mass is one since $`c_0=1`$. Its projection to every specified table is the specified distribution. Indeed the expectation of each character of the table is the mean sign at the sum of its masks. The sum lies in the same subspace and shared marginals include that mask. Each table thus has at most sixteen possible outcomes, with all XORs of its basis answers implicit.

For every forbidden corner $C$ on three positions and every mask $a$, take the span of their three coordinates and $a$. Nonnegativity and the zero marginal give
```math
 \sum_w \mu(w){\bf1}_C(w)(-1)^{a\cdot w}=0 .
```

Inversion makes $`\mu`$ zero pointwise there. Thus only solutions carry mass and a formula with none gives no feasible table family. One coordinate distinguishing two remaining strings makes both weights nonnegative. Conversely the actual pair in either order gives feasible tables. With a guessed differing position and an orientation at most one solution remains, so the entries give all its coordinates. The immediate cost is the number of subspaces.

## What happens with slack

Use $`m=2^k`$ and $`c=1`$ in the [signed power address](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source). Fix any correction cap $h$. There are arbitrarily large permitted prints and a common probability law $`\nu`$ on ordered pairs of full readings with the following properties. Use physical names, their copies and all gate positions. The formula itself is unchanged in all the tests.

* For every parity plus an arbitrary Boolean function of at most $h$ positions, the separation probability on $`\nu`$ is at most $`1/2+C_h\sqrt{k}/m`$. Its lower counterpart at a possibly different constant uses the [public calibration](one-public-parity-law-with-equal-gain-at-every-legal-address.md).
* For any packet of up to $`q\le m^{1/10}`$ binary affine observations of the two readings together, the probability under $`\nu`$ that their joint answers have a refutation through degree $`D=\lfloor c_0 m^{1/6}\rfloor`$ is at most
```math
 \eta_q=O\left(\frac q{B^2}+\left(\frac{q(q+\log B)}B\right)^3\right),
 \qquad B=\lfloor m^{4/5}\rfloor,\qquad 1\le q\le m^{1/10}.
```
  Here $`c_0`$ is an absolute small positive constant. In particular $`\eta_q=o(\sqrt{k}/m)`$. The packet can be selected with arbitrary knowledge of the print. The estimate is simultaneous for all packets. It applies to any processing of their answers that only discards a response with such a refutation.

Use binary polynomial calculus on clause violation polynomials and Boolean axioms. Allow both copies, the outer guard set to zero, the proposed raw answers, the aggregate address, every late computation depending on that aggregate, both completed arrays and a certificate of inequality from a differing array cell. One can use the inequality gate chain too, XORing corresponding bits first. Each affine observation may have its own complete XOR chain. Further gates computing any Boolean function of the resulting packet are allowed. The method does not grant new nonlinear gates on arbitrary unmeasured inputs.

This includes packets on the auxiliary sites of the inequality circuit specified here. For each subspace choose a basis and condition its answer law on survival. This changes the whole table by at most $`\eta_q`$ in total variation. If basis-independent tests are wanted, test **all** rows in the subspace together. They span the same space and all their XOR prefixes still have affine images in the argument below. Shared marginals of the conditioned tables differ by at most $`2\eta_q`$. A queried forbidden corner on a whole clause triggers immediate rejection in the table for its three coordinates. If coordinates are only implicit in the span, first derive them by adding affine rows. In particular one can evaluate each cut in a single table using the parity of its two ordinary parts together and at most $`2h`$ correction positions. Even with different tables for different cuts the upper bound increases by at most $`\eta_{2h+1}`$. Guessing a differing position and **conditioning the whole law on it** is a different test. The slack assertion uses the inequality gates or the distinct completed arrays, without that guess.

## A ternary relation for hiding the violation

Let $`E\subseteq[B]^3`$ be a random relation, each triple included independently with probability one half. We will use one realization of density at least one third. Look along the first axis. For a particular pair $`j,k'`$ on the other axes let $`L_{jk'}`$ consist of all $i$ with $`(i,j,k')\in E`$. Use the analogous links along each of the three axes.

Here is the property needed **after** the reader has seen the relation. Take any $q$ by $B$ binary matrix $P$ and put $`H=\lceil 2q+8\log_2 B\rceil`$. Write $`d_{jk'}`$ for the largest weight of a row-space word supported inside $`L_{jk'}`$. With probability tending to one, simultaneously over all three axes, all the stated $q$ and all their matrices,
```math
 \sum_{j,k':\,d_{jk'}\ge H}d_{jk'}\le 4qB.
```

For fixed $P$, the link maxima are independent. A particular word of weight $a$ fits with probability $`2^{-a}`$. Union over at most $`2^q`$ words. For $`Z=d{\bf1}_{d\ge H}`$ at one link,
```math
 \mathbb E 2^{Z/2}
 \le 1+\sum_{a\ge H}2^{q-a/2}\le 1+4B^{-4}.
```
Thus failure for this matrix costs at most $`\exp(4/B^2)2^{-2qB}`$. Union over $`2^{qB}`$ matrices and sum over $q$. Density follows from the ordinary variance estimate. Fix a good relation. Only existence is needed for the adverse family.

Now draw a uniform edge $`(i,j,k')\in E`$. On each axis specify such a matrix and mark up to $q$ exceptional indices. Say an axis is blocked at this edge if its index is marked or its column is outside the span of the columns indexed by the **complement** of its link. For any three such specifications the probability of all three being blocked is at most $`\eta_q`$.

Indeed a column outside that span has a separating linear functional, hence a row-space word supported on the link and one at the index. When the link maximum reaches $H$, the union of supports of all such row-space words has size at most twice the maximum. The uniform vector of the subspace supported on the link is one with probability one half at each position in this union. Such large links therefore cost at most $`8qB`$ triples per axis. For all smaller links together, the union of the supports of **all** row-space words of weight below $H$ has size at most $`q(H-1)`$. Choose a basis of their span from those words. Including the marks leaves at most $`qH`$ indices per axis. Simultaneous failure costs at most $`24qB+(qH)^3`$ triples. Divide by $`|E|\ge B^3/3`$.

## One unique old source

Include an optional disjoint unique payload on up to one fourth of the old sites. Add an inner guard $g$. Each axis has $B$ selectors, whose OR must equal $g$, with all pairwise conflicts within the axis. Use complete gates with unique extension. Name the selectors $`s_i,t_j,u_{k'}`$ and give them respective status bits $`x_i,y_j,z_{k'}`$. For every triple use exactly one clause from the following two families.
```math
\begin{array}{ll}
 \neg s_i\vee\neg t_j\vee\neg u_{k'} & (i,j,k')\notin E,\\[0pt]
 \neg x_i\vee\neg y_j\vee\neg z_{k'} & (i,j,k')\in E .
\end{array}
```

Each selector $`s`$ and its status $`x`$ have their own fresh block. If $`s=1,x=0`$, require a graph functional pigeonhole contradiction on $`N=\lfloor m^{1/6}\rfloor`$ holes with $`N+1`$ pigeons. Use the [expanding three-matching graphs](what-a-rejected-prefix-proves-about-the-unfinished-clauses.md#a-live-source-hiding-an-impossible-branch) as in [the old-clause test](what-the-old-clauses-still-allow-at-every-measured-address.md#the-old-instance). They have left degree three and bounded right degree. For a fixed $`\gamma>0`$ they have at least $`4j/5`$ unique neighbours for every set of $`j\le\lfloor\gamma N\rfloor`$ pigeons. Grant [Mikša and Nordström, JACM 2024, Theorem 5.8](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=38) with the [literal convention](what-the-cubic-matching-transfer-costs-on-formal-literals.md#source-convention). The degree required is greater than $`2\lfloor\gamma N\rfloor/15`$, including the functionality axioms. One means selected here. Replacing each formal edge variable by its complement gives the cited convention.

For a ternary totality $`a\vee b\vee c`$ use two fresh bits $`p,r`$ and impose
```math
 (\neg s\vee x\vee p),\quad
 (\neg p\vee a\vee r),\quad
 (\neg r\vee b\vee c).
```
For a binary conflict $`a\vee b`$ on signed literals use fresh $p$ and
```math
 (\neg s\vee x\vee p),\quad(\neg p\vee a\vee b).
```
When active, $`p=1`$ and $`r=1-a`$ leave exactly the original clauses and tautologies. When $`s=0`$, independently of $x$, the legal block vectors contain zero and span the entire block including its auxiliary bits. With auxiliaries zero every edge pattern is free. Turn on just one $p$ with a suitable true literal on its next clause, or one $r$ with $b$ true. Subtract the same edge pattern with auxiliaries off.

Add free filler sites. Make every status, block bit and filler imply $g$. At $`g=1`$ the three selected indices must form an edge of $E$. Each selected status must be one, contradicting the corresponding status clause. At $`g=0`$ all these bits are zero and the extensions are unique. Pad short clauses by all polarities on distinct other names. This is a proper uniquely satisfiable old instance. There are $`O(BN+B)`$ used sites besides the payload and fillers, leaving $`F=\Theta(m_0)`$ fillers within $`m_0=\lfloor m/k^3\rfloor`$. The $`B^3`$ clauses on triples use no further names and are polynomially many.

## Keeping the readings on the signed print

Use the [original measurement rule](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source). The $`R=26k(s+2)`$ raw rows include all old positions, with $s$ now the generator's logarithm of array dimension. Take a matrix of full row rank on the fillers. Independent uniform rows fail this requirement with probability below $`2^{R-F}`$. Choose $R$ filler pivots. The outer guard and all its private positions and markers are zero, including on the proposed readings. They take their actual values. At the genuine old solution the inner guard is also zero.

Define a comparison pair as follows.

1. Choose a uniform edge of $E$. Set $`g=1`$, activate its three selectors and give the three corresponding statuses value one. Use zero for all other selectors and statuses, and put zero on all block variables including their auxiliaries. Use the genuine value on the optional payload. The only false clause is the status clause of that edge.
2. Take a uniform $`26k`$-bit string $v$ for the field element and measured suffix. Fix all raw answers giving that aggregate, for instance by using the first share and zeros in the others. Set nonpivot fillers to zero and solve the pivot equations. Compute every prefix, power, check, alias and late value as printed, in the original physical signing. Use the two resulting array endpoints. Keep only addresses giving $`2k`$ distinct hits and two nonzero endpoints.

The second step's acceptance depends only on $v$ and the late data. Thus the edge is still uniform. The existence and choice of suitable late data are justified below. This conditional pair law is $`\nu`$.

Fix a packet. In the substitution keep all raw outputs, both array readings and the proposed address fixed. As old block and status bits vary, adjust the filler pivots affinely. Before the measurements the variable components are now just those bits and the adjusted fillers. Each measurement prefix is affine. After the raw outputs everything depending on them is fixed. Even the second set of chains over all $m$ source positions has coefficients only on the powers and suffix. In an inequality circuit the XORs of corresponding sites are constants. Consequently the packet has a binary linear part in the status and block bits **independent of the chosen edge and the proposed raw answers**. The nonlinear old selector gates only supply constants. Copies and literal flips preserve this assertion. The packet may involve sums across both ordered words.

Use its $q$ by $B$ status columns as $P$ on each axis. On each axis separately form the following marks using only the other columns in the blocks there. Start with an empty list of vectors in the observation space. Whenever an unmarked block has a legal inactive vector whose image is outside their span, take that vector and mark its block. At most $q$ marks are made, using just one vector in each marked block. Every column of every unmarked block is now in that span, by the full-span calculation with its selector zero.

Take a triple with some unblocked axis, say the first. The following is a substitution into a fresh graph pigeonhole system.

* Turn off $`x_i`$. Change statuses along that same axis outside the link to keep the packet unchanged. This is possible by the column-span condition. With the other two axes fixed, all status clauses now hold. No changed index outside the link has an active selector.
* In the newly active block $i$ put in the formal pigeon variables and the above affine values of $`p,r`$. The resulting packet disturbance is an affine combination of the chosen inactive image vectors, with coefficients affine in the pigeon variables. In each marked block put its one chosen vector times the corresponding coefficient. Each of its two possible values is legal regardless of the status change. The total disturbance is zero.
* Recompute the filler pivots and all affected prefixes, using the same substitutions in both words. The final observation values are constants equal to those of the comparison pair. Extra XOR chains remain affine. Gates processing the observations have constant inputs after substitution.

All images are affine. In the Boolean quotient each clause violation becomes zero or a source violation times a padding factor. Each active totality and each conflict was already ternary after gating, so the only nonzero images are the source violations themselves. In particular a marked block needs no semantic inference rule. Both values of its single binary coefficient make each clause true, so the affine substitution makes its violation zero after Boolean reduction. Formal Boolean reductions here cost at most degree three by replacing repeated powers one at a time. Taking both words, complements, imposed affine answers or their complete wiring changes none of these facts.

Linear combinations simulate directly. Multiplication by any variable maps to multiplication by an affine form, obtained one variable at a time and added. In a formal proof there is no degree loss. Even when multiplication is counted after Boolean reduction, allow one extra degree during the simulation, as each summand multiplies a source line of degree at most $D$ by one variable. A refutation would therefore give one of degree at most $`\max(3,D+1)`$ on the graph pigeonholes. Choose $`c_0`$ so this is impossible for large $m$. The bound on blocked triples proves the packet estimate.

## The simultaneous cut estimate

Use the [same random late choices](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator). For each fixed edge, all early positions at any $v$ were chosen before these coins. For clarity the outer affine change is fixed invertible and the unmeasured suffix bits stay zero. Use the [single average over the whole address set](one-changed-sign-at-the-genuine-sat-address.md#average-once-before-using-the-high-list) on $`2^{26k}`$ distinct addresses with $`2^{24k}`$ per field value. Only the specification of early values has changed. The correction can see any of them. In a pair they agree, and ordinary parity outside the array cancels.

More explicitly, freeze the late shares seen by a fixed correction support as in the [low-label comparison](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels). At a fixed point and conditional on the high list, the residual mean can see its prescribed early data and the ordered visible hits. Those early data depend on the edge and $v$, independently of the high matrix. Interpolation through $`2k^5`$ points applies. Use moment order $`2k^4`$ and tolerance $`k^6 2^{-12k}`$. The union costs $`2^{O_h(k^4)}`$ for masks, supports and tables, when the independent edge is averaged first. The [ordinary-group profile estimate](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#factorization-and-finite-differences) then applies to the conditional means, with the same finite differences since the visible kernel is still bounded and independent of the high matrix. To avoid any extra tail requirement, average the early-data kernel over the independent uniform edge **before** applying either estimate, so no extra union is required. Its absolute value bound, visible dependence and value one when no visible cell changes are preserved. Early data at each point and the entire uniform edge list are fixed before taking the moment, so the same interpolation independence applies to these averages.

Consequently the mean of the separation sign times distinctness is at least $`-O_h(\sqrt k/m)`$ simultaneously for all cuts. The [normalization argument](when-one-parity-law-has-to-serve-all-the-surviving-addresses.md#one-fixed-law-of-addresses) applies to the measured addresses too. Across distinct field values the distinctness fractions have zero covariance and total mean of constant order, hence variance of the mean at most $`2^{-2k}`$. The expected proportion lost to zero endpoints is at most $`2^{1-d}`$ for array dimension $d$. The common promise checks, weight tests and span hold with probability tending to one. At the genuine address the local checks hold with probability bounded below. Fix data satisfying all of these conditions. Dividing by the surviving mass yields the stated upper bound. The public group parity guarantee on each distinct-hit reading uses the same high label as every other reading at that field point, so the lower scale applies as well.

## Can a list decoder remove the slack?

I tested [Granha Jeronimo, December 14 preprint, version 1, Theorem 1.1](https://arxiv.org/pdf/2612.22665v1#page=4). At fixed positive rate $r$, gap $`\epsilon`$ with $`r+\epsilon<1`$ and fixed input list size $`\ell`$, grant the explicit code and its efficient list recovery with bounded output from agreement $`r+\epsilon`$. The hope was to use the full signed formula to shrink an input list at each symbol, then verify messages and recover the genuine word. In contrast to the [quotient fingerprint test](what-a-polynomial-fingerprint-of-the-clause-errors-reveals-at-a-proposed-address.md), here even **different** binary measurements at each symbol can be picked after seeing the entire formula.

Suppose an encoder is defined on every old word, and each symbol is any function of one such affine packet. Keep in its input list every symbol supported by at least one packet answer surviving the degree test. Allow arbitrary many symbol positions, chosen using the print and even previous lists, and nonnegative weights summing to one. Once chosen, the packets are fixed independently of the word being encoded.

There is a **single** edge for which a fraction at least $`1-\eta_q`$ of the packets admit the substitution. Average the blocked indicators with the given weights. The success set depends only on the columns, so on that edge it works for *every* choice of nonpivot fillers and every retained address. Fix one address. Varying the nonpivot fillers gives $`2^{F-R}`$ distinct old words meeting the same lists at that agreement. The true old word is also retained. An injective code therefore cannot meet both the input list bound and the bounded output guarantee for this model of obtaining the lists. This is a test of the proposed interface, with no assertion that the new encoder has that interface. The argument also works for encoding strings of physical readings if the encoder accepts all these strings as messages. An encoder of the address alone fares worse if it only queries the address. Every permitted address survives each such test.

Conversely, let an arbitrary efficient list-recoverable encoder be given on old strings. On a unique instance replace the codeword of its satisfying string by repetitions of a fresh symbol. This modified encoder is easy to evaluate by checking the input clauses on its argument. The combinatorial list bound rises by at most one. The singleton lists containing only that new symbol require decoding the unique satisfying word. Conversely, given search on the old instance the original decoder plus a verification pass and this one word give the new decoder. Mere existence of small output lists for a changed code does not supply the algorithm.

## How a proof or a reader can escape

For example, consider any purported pointwise proof of a lower bound $b$ for a particular law of cuts on distinct solutions. Suppose on every candidate pair with the above late checks the law's actual probability of separation plus a weighted sum of local rejection indicators is at least $b$. A local rejection is certified by one packet's degree test. For total absolute weight $A$, averaging gives
```math
 b\le 1/2+C_h\sqrt{k}/m+A\eta_q .
```
Thus even if the law found the two words by unrestricted search, a proof of constant advantage of this form would need weight $`\Omega(1/\eta_q)`$. A dual cost using differences of overlap expectations of functions bounded by one pays at most $`4\eta_q`$ per unit weight on the conditioned tables. This leaves polynomially large weights possible. In particular checking every ternary directly on the entire candidate with unit cost per clause finds the violation.

There is also a sharp reason for keeping the measurements within a packet fixed. An adaptive depth $a$ binary tree of affine questions can use the union bound $`2^a\eta_a`$ over its paths. Conversely, ask the binary index bits on each selector bank as XORs of the appropriate selectors, then ask the three status bits at those indices. In $`3\lceil\log_2 B\rceil+3`$ queries this rejects **every** comparison pair by one literal clause. Its joint final responses are impossible on the true pair. This uses generator names, whereas the failure bound above already permits any initial preprocessing of the signed input.

Finally take the version with no payload. A public procedure can try both guards in their off settings by enumerating signed pairs of sites. Unit propagation with the short clauses recovered from all their polarities sets the old sites, then the source and the downstream gates. Try an array site in both polarities as in the [direct search on the sign family](one-changed-sign-at-the-genuine-sat-address.md#where-the-read-bound-stops) and verify both lifted words. The unknown signs and the extra guesses cost polynomial time even on malformed files. The family therefore leaves unrestricted search available. The gap between the active and independently substituted scores on arbitrary unknown payloads is still open.
