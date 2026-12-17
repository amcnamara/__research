# False addresses in the leading space of a signed clause walk

BIAS, family 947, December 17, r1879. A planted recovery attempt on the [actual two-word problem](../metrics/2026-12-17-rp-gap.md#the-exact-comparison) gives a sharp distinction. With the entire space of parity masks, the leading characters are exactly the satisfying words. One can preserve their equations on a polynomial set of masks by selecting complete clause cubes. **Every proposed address can then have a normalized solution of those equations**, even for input-dependent masks of unrestricted Hamming weight. On the sources below this holds simultaneously for all such tests, including positive semidefinite moment checks, on the genuine signed print with the outer guard off. When all address-subset masks are present, the unconditioned space contains at least $`2^t`$ independent directions, where $`t=26k`$. The full print has only two solutions.

This also blocks an oracle for real sum-of-squares contradictions with a cap on the number of parity masks, even with trials on old positions and arbitrary unrestricted computation by the oracle. The bound on the signed gap concerns procedures whose access to a proposed address is through those oracle answers. A generic reader can inspect and solve the old clauses in other ways. In particular, the elementary version with no payload is easy once the inactive settings are recognized.

## Recovering a planted character

For a proper clause $j$, let $`D_j`$ be its scope, $`f_j`$ its forbidden word and $`p_j`$ its violation indicator. For binary masks $d$ write $`\chi_d(w)=(-1)^{d\cdot w}`$. On functions of masks define

```math
 (T_j v)(a)=-\sum_{\varnothing\ne d\subseteq D_j}\chi_d(f_j)\,v(a+d).
```

For every word $w$, the vector $`v_w(a)=\chi_a(w)`$ has eigenvalue $`1-8p_j(w)`$. Thus the mean operator over clauses has largest eigenvalue one on a satisfiable formula, with the exact solution span there. This uses the full [seven signed observations](peeling-clause-subsets-after-masking-the-public-address.md#the-observations), without assuming independent planted noise.

For contrast, replace the seven translation signs per clause by independent fair signs. Repeat the rows $L$ times, drawing independent signs also between repetitions. On $n$ bits and $C$ clauses, the probability that the maximum over all characters of the mean **per clause** is at least one is at most $`2^n\exp(-LC/14)`$, by Hoeffding. Repetitions can make this exponentially small. On the actual observations identical repetitions change no eigenvalue. Even defeating independent signs this way leaves the eigenvector problem in dimension $`2^n`$.

Dropping translations discards the equalities. Instead keep complete cubes of any clauses at any anchors, using masks $S$, and require

```math
 \sum_{d\subseteq D_j}\chi_d(f_j)\,v(a+d)=0
 \quad\text{whenever the selected cube lies in } S .
 \qquad (1)
```

These are precisely the equations for the zero eigenspace of a positive weighted sum of the included rank-one clause penalties. A penalty here is the square of the left side. With a normalized solution the sum attains zero regardless of positive weights. The full set of cubes would recover the original top space. In a polynomial compression all word vectors still work, including after shifts by dense address masks. The question is what else survives. A stronger version asks for moments $`v(0)=1`$ with $`[v(a+b)]_{a,b\in S}\succeq0`$ and (1) for the selected translates, allowing additional masks for the latter.

## A hard old branch with a single real setting

Use a connected trivalent graph with $`2N`$ vertices in which all cuts with both shores of size at least $`2N/3`$ have at least $`g=\lfloor N/100\rfloor`$ edges. Parallel edges receive different variables. Such graphs exist. In three independent random bipartite perfect matchings a shore of the indicated size with fewer than $g$ boundary edges would have to select between $`N/4`$ and $`3N/4`$ left vertices for large $N$. Each matching maps its left subset to within $g$ of its right subset in symmetric difference. For binary entropy $h$ the probability for one matching is at most $`(N+1)2^{N(h(1/100)-h(1/4))}`$, by the Hamming ball and binomial bounds. Cube this and union bound over $`2^{2N}`$ shores. The exponent is negative. Disconnection has probability at most $`\sum_{j=1}^{\lfloor N/2\rfloor}1/\binom Nj=o(1)`$, by matching a nonempty identical-size pair of vertex subsets in all three matchings.

Subdivide one edge. Use a bit on each new half and an extra bit $p$ entering the subdivision vertex as a third incident bit. Require even parity at every vertex, written with four proper clauses, and require $`p=1`$. The requirements contradict by summing the checks. Setting $`p=0`$ and all edges zero obeys all but the pin.

Use the majority of three fresh bits for each logical bit. A positive or negative literal is the conjunction of the three pair disjunctions with that polarity. Thus the pin becomes three binary clauses and each logical ternary becomes $`27`$ disjunctions of six literals each. Split each six-literal clause into

```math
 (a,a',u),\quad(\neg u,b,v),\quad(\neg v,b',w),\quad(\neg w,c,c'),
 \qquad (2)
```

where $`u,v,w`$ are private. These are disjunctions. Their existential projection is the original disjunction, by sending the threshold to a true literal. In particular arbitrary choices of private variables must not be treated as known bits of the assignment.

Choose an activation $s$. On the triple for $p$, append $`\neg s`$ to the disjunction of its first two bits. Pad the other two pairs by both signs of $s$. At $`s=1`$ exactly the contradictory requirements above apply. At $`s=0`$ impose one particular consistent lift. Use $`001`$ for the pin, zeros for every edge triple, and any fixed satisfying extension of (2) for each occurrence. This satisfies the two remaining pairs. Add free fillers when $`s=1`$ and set them all to zero when $`s=0`$. Enforce the fixed lift and filler settings by implications from $`\neg s`$, padded to proper ternaries on local spare names with both signs. The only actual solution of this block has $`s=0`$. Call the triple positions and private wires the raw positions.

[Sokolov, STOC 2020, Theorem 4.2 and Remark 2.4](https://jakobnordstrom.se/docs/publications/Sokolov20_SemialgebraicProofs.pdf#page=6) give a size obstruction for sign-basis sums of squares after composition with a suitable symmetric gadget, including majority of three. This motivates the choice of triples. The direct composition and reencoding on the same names do not account for the extra private wires in (2), arbitrary parities of their values, and the measured print. We handle those names directly.

## Exposing high-weight differences

Here is a distribution of substitutions for an active block. A random choice of substitution is followed by integration over fresh fair binary variables called coins. The two sources of randomness play different roles. The substitution will be fixed separately for a proposed finite set of masks.

Take the logical variables to be the original graph edges. Set $`p=1`$. Give the two halves of the subdivided edge its original variable and its complement. The subdivision vertex is then satisfied and the old checks become the graph parity equations with exactly one exceptional vertex required odd. Denote this vertex by $o$.

Independently in each triple, choose one slot uniformly and replace it either by a private coin or by a fixed fair bit, with equal probability for the two modes. The other two slots keep the logical bit. For (2) let $`A,B,C`$ be the three logical literal values. Set $`u=\neg A`$, $`w=C`$. If the slot for $b$ was untouched, set $`v=C`$. Otherwise set $`v=\neg A`$, using that $`b'`$ is untouched. The first and last clauses are tautologies under the substitution. Of the middle two, one is a tautology and one is exactly the logical disjunction.

Make one exception. Whenever the slots of $a$ and $c$ are both designated and fixed to make those two literals true, choose uniformly one of the three coordinates of $`(u,v,w)`$. Set it to a fresh private coin, the earlier coordinates to zero and the later coordinates to one. All four clauses are then satisfied. The two end slots belong to distinct triples. Both pin pairs and the gated pair hold at $`s=1`$, since the majority of the pin triple is one. Thus every raw bit is constant, a signed logical bit or a private coin. Each private coin occurs in precisely one raw position. Each nonzero restricted violation is a logical clause violation.

For a raw mask $r$, the restricted character has the form

```math
 \chi_r \longmapsto (-1)^{e_r}\chi_{B_r}(\text{edges})\chi_{J_r}(\text{coins}),
```

with all three indices linear over the binary field. Every selected triple position meets its own coin with probability $`1/6`$. Every selected private wire does so with probability at least $`1/(12^2\cdot3)`$. The relevant choices use at most two triples and the wire's own path. Each triple occurs in at most eight logical ternaries and at most three main positions plus $`8\cdot27\cdot3`$ private positions can charge it. Hence a greedy selection from any mask of size $h$ gives at least $`h/(2(3+8\cdot27\cdot3))`$ independent opportunities. A fresh coin cannot cancel against another raw position. For some absolute $`\alpha\gt0`$,

```math
 \Pr[J_r=0]\le \exp(-\alpha |r|).
 \qquad (3)
```

Given $`K\le\exp(c_0N)`$ prescribed masks for a small enough absolute $`c_0`$, add zero and take all pair differences. One substitution suffices such that **every** difference with zero coin part has weight below $`D=\lfloor g/2\rfloor`$, by (3) and a union bound. This still works if we enlarge the original list by all the translations used in the checked cubes, or by polynomial factors in $N$, reducing $`c_0`$ if necessary.

## The normalized table

For an edge mask $H$ of size below $g$, define $`m(H)=0`$ unless $H$ is a cut. For a cut write $`H=\delta U`$ using the unique shore with $`|U|\lt 2N/3`$. Set $`m(H)=(-1)^{{\bf1}_{o\in U}}`$. Connectedness and the cut bound give existence and uniqueness. Extend by zero on larger masks. Define the real linear functional $`\Lambda`$ on raw characters by

```math
 \Lambda(\chi_r)=(-1)^{e_r}\,{\bf1}_{J_r=0}\,m(B_r).
```

It has value one on the constant. It supplies the following two simultaneous properties for the prescribed masks.

* **Positivity on squares.** For $`M_{ab}=\Lambda(\chi_{a+b})`$, the diagonal is one and $M$ is symmetric. If $`M_{ab}`$ and $`M_{bc}`$ are nonzero then the coin labels of $`a,b,c`$ coincide. Thus all three raw differences are small and all three logical differences are small cuts. The three chosen shores have zero sum of boundaries. Their symmetric difference is either empty or the whole connected graph. Three shores each smaller than a third of the graph cannot cover it. Therefore $`M_{ab}M_{bc}=M_{ac}`$. Each nonorthogonal class has a single signed unit direction, by choosing a representative and taking the sign against it. This proves positive semidefiniteness. [The Lean check](../lean/PlantingSignedClauseMoments.lean) proves the three-shore sign implication and the real matrix implication.
* **Clause annihilation.** For every requested multiplier $`\chi_a`$, include $a$ in the mask list. To compute $`\Lambda(\chi_a p_j)`$, first make the substitution. Any surviving violation is the indicator of a forbidden pattern on the three edges of one vertex. It uses no coin. A nonzero coin label of $a$ therefore kills the product. Otherwise $`|B_a|\lt D`$. Toggling the vertex star multiplies each moment appearing in the three-edge expansion by the required parity sign. Indeed a noncut remains a noncut, and on a cut the toggle adds or removes just that vertex on the chosen shore. The new shore still has size below half for large $N$, and all edge masks have size at most $`D+3\lt g`$. Pairing complementary subsets in that expansion gives zero because the forbidden pattern has the opposite parity. Hence $`\Lambda(\chi_a p_j)=0`$.

The two properties are for the same functional. It need not work on all possible translates at once. The signed local check directly controls differences of high-degree monomials, even if their low-degree supports would be unrelated in the ordinary variable basis.

## Through the two-word printer

Take $B$ disjoint blocks, each with $`W=R+k^2`$ or more fillers, where $`R=(s_{\rm src}+2)t`$ is the number of original individual affine measurements, including all shares, with $`s_{\rm src}`$ the source parameter. Allow also a disjoint proper unique payload. Choose $`B,N`$ polynomially growing so the old instance fits $`n=\lfloor 2^k/k^3\rfloor`$, filling spare old positions with further fillers. For example use $`B=N=\lfloor n^{1/3}\rfloor`$ for large $k$ and a payload of size at most $`n/2`$. All block clauses and gates have linear size in $`N+W`$ before adding spare fillers. The real old word is unique. In one block the $R$ rows on its fillers have full row rank except with probability at most $`(2^R-1)2^{-W}`$. Thus all blocks work except with probability at most $`B2^{-k^2}`$, with the draws made before the late test. Rank of the aggregate rows alone suffices if the individual answers are left free.

Use the [old filler substitution](what-the-old-clauses-still-allow-at-every-measured-address.md#the-literal-substitution) in a less restrictive form. Choose any proposal for all individual answers with the proposed aggregate, any orders and polarities, and an untouched block. Set its switch to one, keeping its raw variables. Solve for its fillers by a fixed binary right inverse, in terms of these variables and all old positions outside the block. Every filler and every affine prefix is now affine, which is sufficient even if many variables occur in it. Give the outer private guard, every outer private variable and every marker value zero. The unmeasured suffix is zero. The measured powers and all nonlinear operations on them are constants for this proposal. Later raw chains have coefficient zero at all the old names and the old measurement wires. Give each remaining name the defining value, with the appropriate two choices at the final array if both endpoints are tested. This uses the [actual measurement order and zero coefficients](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source). Restrict the comparison to prints with the simultaneous legal endpoint promise, so either endpoint exists for each proposed address. Alternatively use the common early system before testing any public late conditions.

Each full physical character now becomes a signed product of one raw character and one outside character. Every clause violation is zero, an original raw violation, or an unchanged outside violation. In particular, the old clauses of the active block reduce literally to (2) and the pin pairs. Both signs used in padding were kept. Pinning either designated old reading or either endpoint to its proposed values adds no nonzero violation. No old word is needed for the oracle input.

First, with no additional trials set the outside positions to their real old values in the mathematical witness. Apply $`\Lambda`$ to each selected physical mask after restriction. The table is normalized and has positive semidefinite differences. All selected translates obey (1), with the same proof for both endpoints. In the **unconditioned** system keep the complete set of $`2^t`$ masks of the $t$ measured address positions, converting signs back to source polarity. For each $z$ the profile on these masks is exactly $`(\chi_a(z))_a`$. These profiles are orthogonal by Walsh summation. Thus no polynomial selection of complete clause cubes on those and any further polynomially many masks can reduce the linear kernel to the two actual characters. Taking extra positive weights cannot remove a zero of every penalty. The witnesses to different profiles need not be the same functional. A polynomial union of requested masks still meets the size bound.

## Projection of a stronger test

In the Boolean function ring over the reals, ask whether there is an identity

```math
 -1=\sum_i q_i^2+\sum_j h_j p_j
 \qquad (4)
```

in which the union of all Walsh masks used inside the $`q_i,h_j`$ has size at most $K$. The $`p_j`$ are the clause violations or additional equations to be set to zero. Coefficients, parity degrees and the number of squares are unrestricted. Take $`K\le\exp(c_0N)`$ as above. Extra old tests can include constraints on the independent payload and old positions in fewer than $B$ blocks. Assume they do not read the remaining blocks. All print-specific pins must agree with the proposal and the substitution just described. For this oracle, **the answer is exactly the answer on the old formula and old trials alone**.

Indeed an old identity is still an identity in the larger system. Conversely choose an untouched block and perform the substitution without fixing the outside variables. Write $`a_i,b_i`$ for the raw and outside masks of each distinct original character in (4), absorbing fixed signs into coefficients. Choose the single functional for all the $`a_i`$. Apply it to (4), leaving the outside ring intact. Every contribution from the active block vanishes by clause annihilation. Each other multiplier uses only the corresponding outside masks. Each square with coefficients $`d_i`$ gives

```math
 \sum_{i,j}d_i d_j\,\chi_{b_i}\chi_{b_j}\,\Lambda(\chi_{a_i+a_j}).
```

This is a sum of squares over exactly the available outside mask set or a subset, by the positive matrix calculation. Thus there is an identity on the outside old variables using at most $K$ masks. It remains valid on the old formula with the untouched block included. This direction does not require that the other blocks have solutions after the trials.

Consequently any bounded address score using the proposal only through answers to this test, even adaptively, has absolute [true minus substituted gap](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress) at most $`2B2^{-k^2}`$ from the filler rank exception. Couple the tapes. The cap, the old trials and every use of the replies must themselves be chosen from common print data, coins and previous replies. Late conditions can be dropped in the common early version. If an implementation suppresses both scores on a common public failure, this adds no difference. If it relies instead on hypothetical endpoint extensions that may fail, the bound requires adding twice the unconditional probability of such failure. No success conditioning is free. When the rest of the procedure may use $z$ directly, only the oracle replacement follows. In particular a rule reading a chosen feasible table, a rank or an optimizer instead of the feasibility bit would require a separate argument.

## Checks and limits

[Run the script](../experiments/planting_a_false_address_in_the_signed_clause_walk.py) with `--print`. The checks at `4e7a82a8c` split three assertions.

1. Enumerating $`161352`$ local restrictions checks the six-literal lift, including all three private threshold positions.
2. On an inconsistent subdivided Petersen system the script forms $`3615`$ raw positions and checks $`19020`$ complete cubes using $`81160`$ distinct masks and $`348`$ orthogonal signed labels. These finite labels use star subsets reduced modulo the incident star. The base graph has no one- or two-edge cut. Pair differences were checked against all shores of size at most four. The four anchors are zero and three dense masks chosen for separated coin signatures. This is an explicit feasible table on this menu, with no growing-size inference from its numbers.
3. For the signed interface alone the smaller logical contradiction pins three bits to one and forbids their conjunction. The switch removes just one pair of the first pin at zero. Using the [signed printer and symbolic substitution checker](../experiments/checking_the_old_clauses_under_every_proposed_power_address.py) at `1f7a5a76c`, the $`25`$-row full-rank case gave $`1404828`$ names and $`5790296`$ clauses. Both true words passed at address $`26`$. Every one of $`32`$ proposed pairs left precisely the same $`117`$ raw constraints, with intermediate affine forms of weight up to $`60`$. Padding a binary pair with a raw name first left a conjunction of two equivalent padded clauses instead of the literal pair required by the checker. Padding it with the switch as specified above gives the asserted exact restriction. The [earlier paired-column check](what-the-old-clauses-still-allow-at-every-measured-address.md#two-signed-checks-and-their-scope) only required aggregate rank. The small print verifies the two-end interface, not hardness of its tiny logical contradiction.

The clean signed archive gave identical output. `SignedClauseMoments.three` and `SignedClauseMoments.positive` at `9eb2d1a77` checked with Lean 4.19, trust zero, on mathlib `c44e0c8ee6` using `propext`, `Classical.choice` and `Quot.sound`. They cover the matrix argument only.

The full operator would solve the planted problem in exponential dimension. The compressed equality test, even with the stated moment and trial extensions, cannot certify a false address out of the leading space on these sources. A successful comparison would have to select the actual character among the feasible directions, or use a different statistic. Nothing here bounds all polynomial-time samplers on the genuine pair.
