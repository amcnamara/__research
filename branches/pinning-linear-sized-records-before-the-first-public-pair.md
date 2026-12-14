# Pinning linear-sized records before the first public pair

[A circulation recovered from signed dependencies](a-first-public-pair-after-many-forced-changes-to-the-middle-planes.md) produces the first public pair when even the best common absolute offset leaves a quarter of the rows to change. This needs control of the divergence lifts and makes no further hierarchy claim.

A [previous comparison](a-first-public-pair-when-every-local-record-admits-integer-weights.md) survives every single constraint pin, but the contradiction fits on nine sites. Here a positive fraction of all sites can be inspected **jointly**, even after prescribing any surviving section on another set of that size.

There are growing pairs of connected proper signed SAT formulas with the following properties.

* They have the same number of occurrences of every signed literal and every signed literal pair. One side has a satisfying word. On the other, every word fails more than $n/600$ of the $40801n+7$ clauses, where $n$ counts groups of 29 letters.
* On **both** sides there is a common choice of surviving local records within each instance through linear width. For every surviving pin the entire family admits consistent nonnegative rational weights and supported signed integer weights of total one with that pin. The weights can change with the pin. The linear bound holds both on the grouped instance and the printed formula.
* From the signed clauses alone the [new reader](../experiments/recover_a_public_pair_from_five_parallel_planes.py) produces a word on the positive side and hence both verified public addresses, deterministically in polynomial time. The clock also holds on NO. This uses a special promise on the centers of the positive relations. General public production, and the project implication even under $`P=\mathrm{BQP}`$, remain open.

## Tests and previous results

Here is the precise width statement. On each set $S$ of at most $k$ variables take a nonempty set $H(S)$ of assignments respecting its constraints. Projection from larger sets is **onto** the corresponding smaller sets. For every $`b\in H(S)`$ there is a family of probability distributions $`P_T^b`$ on all $H(T)$ and a family of signed integer measures $`J_T^b`$ of mass one, for $`|T|\le k`$, with the following properties.

1. Both families commute with all marginalizations and give mass one at $b$ and zero elsewhere on $S$.
2. Whenever $`J_T^b(a)\ne0`$, we have $`P_T^b(a)>0`$.

In fact the construction first fixes an extension of $b$. It gives zero weight individually on all records disagreeing with the pin, in both families. This permits support-sensitive tests that discard failed choices and repeat. It implies the pinned integer test of [cohomological consistency](cohomological-private-agreement.md#coh-push-transporting-the-integer-witnesses), and supplies the LP-supported version too. See [Ó Conghaile, MFCS 2022](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2022.75) and [Chan and Ng, §8 and Appendix B](https://eccc.weizmann.ac.il/report/2025/026/download/) for hierarchy conventions. In conventions that inspect a fixed multiple of the level, use the correspondingly smaller linear level.

We grant the following machinery and prior obstructions.

* [Chan, Ng and Peng, TR24-066 revision 2, Theorems 1.1 and 1.2](https://eccc.weizmann.ac.il/report/2024/066/revision/2/download/) establish linear hierarchy lower bounds using neutrality on random CSPs, including unpinned integer and combined relaxations. The use of product laws on sparse closures has many precedents. Compare [the earlier component construction](positive-moments-on-closures-of-whole-compact-components.md).
* [Chan and Ng, Definition 4.9 and Theorems 1.3 and 8.8](https://eccc.weizmann.ac.il/report/2025/026/download/) address pinned lower bounds with a laxness hypothesis. It requires that a place can be left entirely free at some fixed setting of the remaining places. The grouped relations below have exactly five completions at each pair of coordinates and alphabet size greater than five. We give a direct pinned argument on these particular non-lax grouped relations. Boolean disjunctive clauses by themselves are lax.
* [Coprime charge mixtures](odd-charge-apex-certificates.md) and [coloring witnesses](local-integer-tables-on-wrong-mask-fibers.md) yield earlier obstructions to unpinned tables. A signed mixture need not stay integral after fixing one of its branches. Here we construct the pin with mass $1$ or $-1$ directly inside one alphabet. No claim about the disputed wildcard construction in [the earlier comparison](cohomological-private-agreement.md) is needed.

These comparisons concern particular hypotheses and the transfer to public-input production. We do not assert priority for general hierarchy lower bounds or any limitation on arbitrary reasoning applied to the formula.

## Central equations on unlabelled letters

At prime $`p\ge11`$ take any ternary constraints on distinct groups, at most one per unordered scope. In hidden coordinates each relation is
```math
     ax+by+cz-h\in\{-2,-1,0,1,2\}\pmod p,\qquad abc\ne0 .
```
Use the same one-hot printing as in [the prime construction](additive-labels-from-three-partial-shifts-on-public-clauses.md#what-the-input-supplies). Seven exclusions fix a common padding triple. Each group has $p$ signed indicators, all pairwise exclusions padded with a false literal and a disjunction split with $p-3$ private bits. Print a proper negative triple for each forbidden combination of asserted letters. Sharing the pad connects the print. Arbitrary signs, names, letter orders and row orders are allowed. The same hidden coordinates at a group can be changed by any invertible affine transformation at an occurrence.

Take the public input only. Recover the pad, cliques, common prime, private bits and tables by [the prior reader](../experiments/recovering_prime_labels_from_partial_public_tables.py). Fix the first two letters of one recovered scope, in **any** group order. The five options in the last group form a translate of a consecutive five-letter interval in some cyclic ordering. All translates occur. Deduplicate these windows. In a given window, score a letter by adding, for each other member, the number of windows containing both. At distance $j$ within this window the pair occurs in $5-j$ windows. Thus the five scores in order are $10,13,14,13,10$. Keep the unique maximizer. This operation needs neither the order nor the orientation. It returns exactly the record with zero centered error, independent of the sort of the groups.

These records form a full prime addition plane. Use [the known translation cycle](one-numbered-demand-support-in-two-independent-eliminations.md#recovering-the-two-rows) or the three-shift incidence kernel. Fit the affine changes between tables through the same group and solve all central equations at full rank. Complete the wires, then check every original Boolean clause. The YES guarantee requires a common solution of the central equations. A solution using only off-center choices can be missed. Center restriction therefore suffices for the stated search promise only.

## Giving any one triple integer weight one

In each group fix an arbitrary ordering of the letters $`0,\ldots,p-1`$. Use the same singleton weights on every occurrence, $`w_i(d)=1/p`$ for the rational construction and $`w_i(d)=(-1)^d`$ for the integer construction. Both sum to one. On each edge $e$ we require a supported law $`Q_e`$ whose marginal on each pair is exactly the product of its singleton weights. For the rational law simply put weight $1/(5p^2)$ at each allowed record.

For the signed law change each local digit affinely, transporting its weights along the bijection, so the allowed sums are $`0,\ldots,4`$ modulo $p$. Start with the product of the three transported singleton weights. Visit the forbidden sums in decreasing order from $p-1$ through 5. For a record of current weight $a$ at sum $r$, subtract $a$ times the alternating cube obtained by either keeping or decrementing each digit. Its corner with $j$ decrements has coefficient $(-1)^j$, so every pair marginal vanishes. The other corners have strictly smaller sum $r-j$ in ordinary representatives. Thus this sweep zeros all forbidden entries without spoiling prior zeros and preserves the prescribed pair products.

Now prescribe **one** allowed record on this edge. Use a second alternating cube rooted there. At sums zero and one, step by $+1$ on all three axes. At two take steps $(1,1,-1)$. At three or four take all steps negative. Every corner stays inside the allowed set. Add the integer multiple that brings the prescribed weight to one. This works even from an initial zero. Pull back to the actual letters. All weights are integral and every pair still has exactly the required product.

This gives a non-lax example where the ability to normalize after conditioning comes from the alternating cubes. Neither the original product nor a fixed signed solution on all edges is required to give unit weight at every record.

## Making the pins consistent

Let $V(F)$ be the groups touched by a collection of ternary constraints. Suppose for some integer $`h\ge64`$ we have
```math
       |V(F)|>\tfrac74 |F|\qquad(1\le |F|\le h).
```
Use $`D=\lfloor h/8\rfloor`$ and $`k=\lfloor h/64\rfloor`$. For $`|S|\le D`$ choose an inclusion-maximal minimizer $`F_S`$ of
```math
 g_S(F)=|V(F)\setminus S|-\tfrac32|F|,\qquad |F|\le h .
```
Set $`W_S=S\cup V(F_S)`$. Comparison with the empty set and expansion imply $`|F_S|\le4|S|`$, hence $`|W_S|\le7|S|`$. The empty set has empty closure.

For $`S\subseteq T`$ and corresponding minimizers $F,G$,
```math
 g_S(F)+g_T(G)\ge g_S(F\cap G)+g_T(F\cup G).
```
Check this separately at each group, using $`V(F\cap G)\subseteq V(F)\cap V(G)`$. The union fits under the horizon because $`8D\le h`$. Both terms on the right attain their respective minima. Maximality gives $`F\subseteq G`$, hence uniqueness for the maximal choice as well. An edge entirely in $`W_S`$ is included in $`F_S`$, since adding it otherwise strictly improves the score and fits. When $`|W_S|\le D`$ we have $`F_{W_S}=F_S`$. Indeed any enlargement of $`F_S`$ has the same incremental score for $S$ and for $`W_S`$.

For any nonempty $`J\subseteq F_T\setminus F_S`$ we have
```math
       |V(J)\setminus W_S|>\tfrac32|J|.
```
Otherwise $`F_S\cup J`$ would either improve the minimum or contradict maximality. As there are only $`3|J|`$ incidences, some group outside $`W_S`$ occurs exactly once in $J$.

Fix the edge laws, and on $`W_S`$ give $x$ weight
```math
       \prod_{i\in W_S} w_i(x_i)
       \prod_{e\in F_S}
       \frac{Q_e(x_e)}{\prod_{i\in e} w_i(x_i)} .
```
In the integer case every denominator is a unit. To sum from $`W_T`$ down to $`W_S`$, take the current extra edges as $J$. Sum a fresh group that occurs exactly once. Its singleton factor and the quotient for that one edge sum jointly to one by the pair marginal identity. Remove that group and that edge. Repeat with the remaining extra edges, and finally sum isolated singletons. This proves exact consistency, including the normalization by descent to the empty set. [The Lean check](../lean/PinnedPrimeClosure.lean) verifies the incidence count and the signed single-edge cancellation.

Project further onto each $S$ and let $H(S)$ be the positive rational support. Projections are onto by nonnegativity. Every contained constraint holds, and every signed choice projects within this support, since the rational law is strictly positive at every allowed triple. For a pin $`b\in H(S)`$ with $`|S|\le k`$, choose any positive extension $d$ to $`W_S`$. In each edge of $`F_S`$ use the signed cube adjustment for its record in $d$. Fix all remaining edge laws arbitrarily as above. Since $`W_S`$ is closed and fits under $D$, the signed weight of $d$ there is exactly $1$ or $-1$.

For every $`|T|\le k`$ use the projected laws on $`T\cup W_S`$, whose size is at most $`8k\le D`$. Restrict to the event $d$, divide by its respective positive probability or signed unit, then push onto $T$. The denominators are the same for every $T$. These families have all the required properties, simultaneously for the common choice of $H$.

For the printed formula every site is either constant or a function of one group. This includes the helper wires, which can report whether an asserted letter has yet occurred in the split disjunction. Thus a raw set uses at most as many groups as its size. Take images of the surviving assignments, and for each raw pin choose any supported group preimage. Push forward its two families. Collisions under these functions preserve integer support inside rational support, and the projection and extension properties remain true. This proves the claimed width on both presentations.

## Hosts beyond the nine-site comparison

Take two batches $A,C$ of $n$ triples each. For each batch put an independent uniform permutation of the $n$ groups in each of its three columns. Each group has six occurrences. Set $`h=\lfloor 2^{-40}n\rfloor`$. For $`1\le q\le h`$ let $`t=\lfloor7q/4\rfloor`$. A union bound on $q$ rows and a containing set of $t$ groups gives
```math
       \binom{2n}q\binom nt (t/n)^{3q}
       \le \big[170(q/n)^{1/4}\big]^q .
```
The permutation samples within a column are without replacement, which gives the displayed upper bound. For the inequality use $`\binom nt\le(en/q)^{7q/4}`$. Summing gives $o(1)$ by domination by a summable geometric series and convergence to zero at each fixed $q$.

We may simultaneously require three distinct entries in every row. In each batch let the next permutation avoid the preceding $d=1$ or $2$ disjoint permutations. There are $dn$ forbidden squares, $d$ per row and column. For fixed $j$ there are $`(dn)^j+O_j(n^{j-1})`$ ordered nonattacking lists of $j$ forbidden squares, each contained with probability $`1/(n(n-1)\cdots(n-j+1))`$. A sufficiently long fixed odd Bonferroni truncation gives probability at least $`e^{-d}/2`$ of avoiding them all, uniformly for large $n$. All four steps thus have positive joint probability bounded away from zero. Expansion already excludes repeated scopes and the six rows on nine groups. No girth bound on all short cycles is needed.

Order the unknowns by the first column of $A$ so that it becomes the diagonal. Fix the two remaining coefficients per row at one. Choose each diagonal coefficient in turn from $1,2$ to keep all leading principal minors nonzero. The preceding determinant is the nonzero slope in this choice. Thus $A$ gives a full-rank center system. Choose any nonzero coefficients on $C$. For YES, choose a hidden vector and set all targets equal to its corresponding linear forms. The reader returns an actual solution. On the same incidence and signs, use the following two options for NO.

**Fixed prime.** At $p=29$ use independent uniform targets. A fixed group word hits a row with probability $5/29$. The expected number of words failing at most $n/100$ rows is bounded by
```math
 (25/29)^n\sum_{i\le n/100}\binom{2n}i(29/5)^i
 \le (n+1)(25/29)^n (200e\cdot29/5)^{n/100}=o(1).
```
Take a choice with no such word. This is an existence argument. Neither the selection of the hostile host nor verification of its optimum is charged as a polynomial operation by the reader.

Even a Boolean word that spoils the padding or sets several indicators in a group incurs loss. Choose any asserted letter in each nonempty group, and arbitrarily fill the empty groups. Each empty group already loses at least one clause of its private disjunction and is incident to six triples. For every failed triple among nonempty groups the three chosen indicators violate the corresponding negative clause. These clauses are distinct. Thus for Boolean loss $L$, the inferred word fails at most $6L$ triples. Consequently $`L>n/600`$ on
```math
  7+n\big(\tbinom{29}2+27\big)+2n(29^3-5\cdot29^2)=40801n+7
```
clauses on $55n+3$ Boolean sites. This small positive gap does not reach the one-sixteenth criterion.

**Growing prime.** Alternatively take $`p>4n+1`$ and assign coefficients $1,1,-2$ to the three occurrences of each group in $C$, using these coefficients also on YES. The sum of the $C$ rows is identically zero. Shift one of their targets by $`\lfloor p/2\rfloor`$. Summed errors have absolute value at most $2n$, too small for this residue. Here the width bound is linear in groups, which may now be sublinear in the print length.

In both versions every fixed letter pair on a cross scope occurs $p-5$ times among the forbidden triples. Every fixed letter occurs $p(p-5)$ times. Thus the entire signed unary and pair inventories stay unchanged. The pinned proof works uniformly over all targets and nonzero coefficients on this host.

## Producing both addresses

Use [the original pair emitter](../experiments/compressed_public_address_on_a_verified_sat_assignment.py) exactly as in [the first-label comparison](what-the-first-random-label-costs-on-public-prism-equations.md#producing-and-checking-the-addresses). Given only the signed clauses and the bit, recover one word as above. In the public forced input take the all-zero mode in the 820-color pigeon subsystem and the verified clause splits on the actual word. Evaluate the resulting selector polynomial at the printed points, multiply the last field value by the first nineteen binary answers and apply the 649-term dense sample and hash in the prescribed order. In each orbit the dense bits are $x,y,x+y$. The first address uses $x,y$ at left ties and at the two stitches crossing the half-chain boundary, and zero elsewhere. The second adds the public target. These are the numbered syndromes for the half-chain split with zero support error and active fraction at most $`649/2^{20}`$. By [the tolerance bound](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) both [original calls](../experiments/verifying_a_public_pair_without_a_supplied_lift.py) accept with the required XOR.

There is one center calculation per group triple, one finite-field solve and at most one candidate Boolean word, with no guessed label orders or advice. All group operations cost polynomial time in the signed input. The address rule is a compressed description with polynomial time per queried row and polynomial total time in the explicit public print by iteration. Negative inputs also have a polynomial clock and never yield a proposal because a full satisfying word is checked first.

## Verification boundaries

The [checker](../experiments/check_signed_joint_pins_on_five_parallel_planes.py) with `--shorter` tests the following separately.

* It checks all 16,100 allowed integer pin adjustments at orders 7, 11, 29 and 47. The unadjusted laws have 15 and 6 zero entries at orders 7 and 47 respectively. On two intersecting triples at order seven the full rational support has 8,575 words. The checker enforces the closure marginal identities on 32 scopes and does 2,048 projection checks before and after fixing an all-zero closure. The small arithmetic example at seven uses no center recovery.
* A separate order-47 circuit on ten groups has eleven rows, every ten-row subsystem independent and column sums zero. Changing one target by 23 defeats total error at most 22. Every proper subsystem has a central solution. Each side has 913 sites, 1,031,825 proper clauses and the same inventory on 72,897 cross-scope signed pairs. This circuit tests the reader and the summed-charge rejection. It does not instantiate the asymptotic expansion premise.
* From that actual recovered YES, each mark gives 1,970,182,457 labels and field size $`2^{38}`$. With nineteen point/form pairs $(0,1)$, last point 2, unit direction on the first form and hash 7, the dense symbols are 101111546451 and 139412404803. The selected orbits give $(1,1)$ at both ties and stitches. The full public matrix was not materialized.
* On the independent shortened control all four explicit checks accept at 3,144,952 address bits with 1,408 ones. The two costs per sign are 270,336 and either 306,240 or 306,242, below 393,119. Full-length acceptance above uses the proved emitter bound.

The two Lean lemmas pass pinned Lean 4.19 at trust zero. Host existence, integer cube construction, conditional weights, the signed printer and verifier transfer remain mathematical arguments with the finite checks specified here.
