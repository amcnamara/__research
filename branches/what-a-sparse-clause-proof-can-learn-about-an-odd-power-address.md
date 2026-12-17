# What a sparse clause proof can learn about an odd-power address

December 17, 2026. BIAS, family 947, r1876. Working proof.

The [degree test](what-the-old-clauses-still-allow-at-every-measured-address.md) leaves all proposals alive. A reader might instead combine very long products, reuse lines across branches and let high terms cancel. Here we can **remove the degree cap entirely**. Count the distinct products of signed bits that occur anywhere in a derivation. Allow an arbitrary field. Even the least such count for refuting a trial agrees at every proposal up to an exponential cutoff on the old instances below. The trial itself can be false on the old solution. For one application, a small directed acyclic graph of cases with literal contexts and bounded-degree reasoning at its leaves cannot reject even one wrong proposal.

A second construction concerns a cover of the true old assignment by trials fixing old positions. To reject a wrong proposal by such trials, one trial must already specify every bit of an arbitrary unique payload by the polarities it fixes. This remains a necessary condition even if the cover comes with no proof that it covers.

The results apply to particular ways of using the public polynomial calculus rules. A computation acting directly on the printed clauses, including one that searches for the two actual words and checks them, is outside these lower bounds.

## Distinct products

Use polynomial calculus resolution (PCR) as in [Mikša and Nordström, Definition 2.2](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=7), taking each bit and its opposite as separate letters. A clause gives the product of indicators of its falsifying bits, set equal to zero. Write each line by its left side. Keep the linear complementarity axioms $`x+\bar x-1`$. We allow automatic reduction of repeated letters to one copy and of conflicting products to zero. A surviving monomial is a **cube**, a consistent partial assignment. The empty cube is the multiplicative identity. Take these cubes as a formal vector space basis. In particular $`x+\bar x`$ and $1$ are distinct vectors, even though the axioms allow their difference. The multiplication operators are linear and can have kernels.

For a finite set of cubes $M$, allow the axioms that fit, linear combinations and multiplication by either letter of a bit whenever the result fits after collecting like terms. All lines must have support in $M$. Write $`I(M)`$ for the resulting subspace. No closure of the set of cubes under division is required. Write $`\mu(v)`$ for the least size of a set supporting a proof of $v$, or infinity in the absence of such a proof. Reusing products, in any number of different rows, costs nothing extra. A lower bound here also lower-bounds ordinary PCR refutation size by applying the reductions to its lines.

For this measure a graph functional pigeonhole formula $P$ from the [old construction](what-the-old-clauses-still-allow-at-every-measured-address.md#the-old-instance), on $N$ holes and $`3(N+1)`$ variables, has

```math
                         \mu_P(1) \ge 2^{\Omega(N)}.          \qquad (1)
```

Indeed [Theorem 5.8](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=38) gives degree linear in $N$ for the expanding graphs there. [Theorem 2.3](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=8) gives exponential ordinary PCR size, counting with repetition. To see why this implies (1), take a proof using $S$ cubes. Retain the first linearly independent rows in proof order, skipping any row in the span so far. There are at most $S$ retained rows. Each needed predecessor can be recomputed by a linear combination of previous retained rows, using at most $S$ rows of at most $S$ terms each. Include the last conclusion even if dependent. Simulate a reduced multiplication by multiplying formally, and removing each repeated or conflicting pair using the Boolean axioms or the identity

```math
                x\bar x=x(x+\bar x-1)-(x^2-x).
```

Each correction costs polynomially many terms in $N$ since its remaining monomial is a cube. This gives ordinary PCR size polynomial in $`N,S`$ and proves (1). The same argument permits a polynomial number of extra input rows if each has a polynomial size proof from $P$.


## Project a proof without paying for cancellation

Take disjoint systems on variables $A$ and $B$. A joint cube is a pair of cubes. Project a supporting set $M$ for a joint derivation to its two coordinate sets $`M_A,M_B`$. Each has size at most $`|M|`$. Put $`U=I_A(M_A)`$ and $`V=I_B(M_B)`$. We have the implication

```math
  1\notin U,\quad 1\otimes v\in I_{A,B}(M)
                     \quad\Longrightarrow\quad v\in V .     \qquad (2)
```

Here $1$ is the **coefficient vector of the empty cube**. Take linear functionals $p,q$ killing $U,V$, respectively. Every joint line $f$ satisfies $`(p\otimes q)f=0`$ for every such pair. This holds on disjoint axioms and is linear. For a multiplication on side $A$, first contract the parent against $q$ on the other side. The result pairs to zero with all $p$, so it belongs to $U$ by finite-dimensional duality. Its product fits $`M_A`$ because multiplication commutes with contracting the other coordinate, and the joint **child** fits $M$. Thus the product belongs to $U$. The argument on side $B$ is the same. It is not necessary that the product of every individual parent term fit the prescribed support.

Finally, if the empty cube is outside $U$, some $p$ killing $U$ detects it. Applying this $p$ to the pure conclusion gives (2). If the joint target is $1$, at least one projection supports a refutation. In particular, over disjoint systems the minimum support price of a refutation is exactly the smaller of the two prices.

[SparseOldReadings.lean](../lean/SparseOldReadings.lean) at `c0395ae71` checks the contraction, induction and pure conclusion in `act`, `keep` and `pureLine`. It uses the dual separation argument from [OldAddressProjection.lean](../lean/OldAddressProjection.lean) with formal coefficient indices. The spaces and admissible operators are parameters. The argument does not assume a product-shaped menu. Lean 4.19 with `-t0 -DwarningAsError=true` accepted both modules compiled in dependency order with the standard three axioms. The reduction of the printed clauses and the size estimate (1) are separate arguments.

## The price on the actual print

Take exactly the [interleaved old layouts](what-the-old-clauses-still-allow-at-every-measured-address.md#the-old-instance), with short old clauses padded inside their own block on nonfillers, always using both signs. Every filler occurs in the old formula only in its conditional pin. Use the same notation

```math
 m=2^k,\quad n=\lfloor m/k^3\rfloor,\quad R=26k(s+2),
 \quad W=R+k^2,\quad B=N=\lfloor(n/(32W))^{1/3}\rfloor .
```

Here $B$ counts blocks. Their ordinary variables are activations and graph bits. The payload is disjoint. Allow arbitrary old pins, even chosen after seeing the layout and the signs. Substitute their values in both formulas first. Inconsistent pins can simply be rejected on both. Also allow extra test equations on the payload and ordinary variables of touched blocks. A block is touched by a pin on any of its sites, or by an extra test using it. Leave at least one untouched block. Write $O$ for these old clauses and tests alone. Take any target line $v$ in the retained ordinary variables and payload, marking any block it uses as touched too.

Write $`C_z`$ for the generated print including the old tests with outer guard zero and proposed address $z$. We may fix either corresponding array endpoint consistently. On the simultaneous event that every designated run spans the $R$ measurement coordinates, for **every** such trial and line,

```math
               \min\{\mu_{C_z}(v),L\}
                   =\min\{\mu_O(v),L\},
       \qquad L=\lfloor 2^{c_0 N}\rfloor                      \qquad (3)
```

for a sufficiently small absolute $`c_0\gt0`$ and sufficiently large sizes. In particular choose $`v=1`$. The event fails with probability at most $`m2^{-k^2}`$.

To prove this, choose one untouched block. Set its activation to zero. Retain its graph variables as the first factor. All other old variables outside that block constitute the second factor, except that free fillers of the other blocks are set to zero. Already pinned fillers stay pinned. Their implications with nonzero assigned values were simplified in both formulas at the start.


Reset the raw prefix vector after each ordinary old step using the chosen block's following run. Before its reset, a prefix coordinate is constant or one literal of the latest ordinary bit, since unchosen fillers in the gap are constants. The increment to be cancelled has the form $`b+cx`$ over the binary field for that one bit $x$. The full span gives preimages of both $b$ and $c$. Each run site thus gets a constant or a literal of $x$. The same holds during the reset. The final extra run pays for any required constant answers, including correction for trailing pinned fillers. Their sums give the proposal. The literal substitution works over **every** proof field, because it is constructed on bits. No expression of a many-bit XOR as a field-linear sum is needed.

Set the markers, other private variables, aggregate gates, powers, later computations and array as in the [two-endpoint substitution](what-the-old-clauses-still-allow-at-every-measured-address.md#removing-a-factor-from-a-mixed-proof). Even the repeated occurrences used by aliases get the same values or literals, with the prescribed polarities. Each definitional clause that now holds identically gives a zero cube. The first factor's residual old clauses are the graph axioms possibly with literal padding. These have polynomial size proofs from $P$. The remaining nonzero axioms are old axioms of $O$ independent of the chosen block. This last point uses padding on nonfillers.

The substitution maps a cube to zero or one cube and never increases cumulative support. Multiplication by a wire becomes multiplication by a literal, zero or identity. For a derivation below $L$, (1) excludes a refutation in the projected graph menu. Hence (2) gives a proof of the same target on the other side on at most the original number of cubes. It works inside $O$, since its input rows are still present. The converse uses $O$ directly inside $`C_z`$. This proves (3). It also works with the outer contradiction removed and the markers fixed to zero.

This is an exact comparison of **minimum support cardinalities**. A specified joint menu only guarantees a proof on its projected menu after the substitution. Those cubes might be missing from the original menu. Equality for a specified menu follows if it contains the lifted projected cubes on retained variables. Nor does (3) identify the numbers of sequential proof steps required.

For a score of magnitude at most one whose access to the proposed address is through the answers in (3), even giving these prices for free, the [matched signed gap](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress) satisfies

```math
                      |\Delta|\le 2m2^{-k^2}.
```

Adaptivity and arbitrary common computation on the signed input do not change the comparison. Couple the coins. On the good event every reply agrees. On the complement the absolute difference is at most two. If the address enters the computation separately, one can still replace these replies by the old-only prices at a cost of at most $`4m2^{-k^2}`$ in signed gap. The remaining computation may then have its own gap.

### Branches that share subproofs

For example, take a finite acyclic proof of cases in any one field. At the root the context is empty. A context is a partial assignment of **any printed bits**, including helpers. A node may branch on a bit and send each answer to a child with any subassignment of the extended context. It may forget previous literals. At a leaf require a PCR refutation with the context bits fixed. For the contradiction below use no additional old pins at the root.

Each node yields the context indicator as a zero line by reverse order. At a leaf multiply the proof by this indicator. The product with each input clause agrees with the product using the clause simplified by the context. One obtains it by multiplying the original axiom by successive context letters. A complementary pair axiom on a fixed bit gives zero after this multiplication. The simulation respects every rule. At a branch multiply each child line by the letters missing from its extended context. Summing the two indicators gives the parent indicator by the complementarity axiom times the parent. An answer conflicting with the context contributes zero. Already determined tests can be omitted. A child line may be reused in any number of steps.

Consequently if there are polynomially many nodes, and each leaf has polynomially many distinct cubes, a polynomial support refutation follows. The cost of adjoining contexts to axioms is polynomial in the print size per node, and lifting a whole derivation by a fixed indicator costs at most one product per available cube. This argument even permits arbitrary leaf degree. Bounded-degree ordinary polynomial calculus proofs at leaves qualify by expanding in signed literals and reducing. The root would refute the proposal. But $O$ has a real solution, so (3) rules this out at **all** proposals, including every wrong one, for all sufficiently large good prints. This covers neither arbitrary branching programs nor contexts described by arbitrary functions.


## Where the payload appears in a cover

Now let the reader supply a collection of partial assignments on **old positions**, with no requirement that they form a tree. We assume only that at least one agrees with the true old word. The collection may depend on the proposed address. Call it successful at rejection if every assignment in it admits a refutation of that proposal using fewer than $L$ cubes after the assignment is imposed.

For a second family take any proper unique payload $H$ on $`p=N`$ bits $`u_1,\ldots,u_p`$. Attach $N$ blocks to **each** payload bit, with the same $N$ holes per block. Put the payload first, then the blocks consecutively. Inside each block give each ordinary bit a run of $W$ fillers of its own block, and add a final run. This fits since

```math
           p+pN\big((3N+4)(1+W)+W\big)\le n
```

for the earlier sizes and all sufficiently large $k$. Add any spare fillers to the final run. Only one block needs to be left unpinned, because the proof here fixes all the others to actual values.

In a block attached to $`u_i`$ store every bit $x$, including the activation and all fillers, as $`x'=x+u_i`$ in binary arithmetic. There are no new helper sites. The following proper clauses realize this change. Write primes on literals to indicate the same polarity on the stored name.

- Replace each binary clause $`D\lor E`$ by $`\mathrm{NAE}(D',E',u_i)`$.
- For every three-literal clause in the block use NAE on its three primed literals. NAE means not all equal and uses both opposite proper ternaries.

Complementing all inputs leaves NAE unchanged. Thus each binary clause is recovered. On each positive pigeon triple the extra negative clause follows from the pair exclusions. On the released collision the extra clause is $`x\lor y\lor\neg a`$ for the two colliding edges $`x,y`$, since the original clause is $`\neg x\lor\neg y\lor a`$. Both edges are true at the clamped assignment when $a=1$. These are all the three-literal clauses of a block. Hence the original old formula still has exactly one word. This use of payload bits as masks is distinct from the [three random rows and new majority names](a-guess-at-any-reprinted-site-for-the-genuine-address.md#reprint-the-old-instance).

On the same simultaneous span event, **every member of a successful collection agreeing with truth touches every block**. Otherwise leave one such untouched block at activation zero, fix the payload and all other blocks to truth and adjust the untouched block's runs. The prefix entrances and the requested final correction are constants. A stored graph input, in the free block, is a literal of a graph variable. Its run consists of constants or literals of that same variable, since its mask is fixed. The old clauses remaining after undoing the fixed mask are the graph clauses and the extra negative pigeon triples. Each extra triple is an immediate multiple of a negative pair. All other nontrivial constraints disappear under the literal substitution. A small refutation contradicts (1).

This costs at least $`pN`$ distinct pinned positions on each truth-preserving member. More importantly, on the actual old word each such pin is on a known clamped bit, stored with the polarity of its payload bit. For a named site with clamped value $e$, physical sign reversal $s'$ and fixed value $b'$, the pin on that member gives

```math
                              u_i=b'+s'+e
```

over the binary field. Thus an explicit successful cover contains the full payload in its literal values, repeated across the blocks, relative to the public construction map. This is a necessary condition. The argument does not identify a true branch internally, demand such a cover from an arbitrary distinguisher, or cover tests of parities instead of individual pins. For instance the stored activation plus its payload bit is the ordinary activation, which has a known value on the unique solution.


## Checks and limits

[The sparse table calculation](../experiments/projecting_an_arbitrary_table_of_signed_clause_products.py) at `8c283dbc5` varies the permitted products on two pairs of bits. It computes all products of linear combinations that fit the table by first eliminating out-of-table columns. Over each of the fields of orders two, three and five it checked 120 tables, including 27 joint refutations and 99 unrefuted marginals, with 534 projected basis lines in the tests of (2). In 56 tables per field elimination across products added a line beyond those available from multiplying the current basis rows individually. The script also checked the product dimension in 24 specific rectangular tables per field. The proof of (2) needs no such dimension identity.

[The literal substitutions](../experiments/checking_signed_cube_substitutions_in_the_old_measurements.py) at `ec8b3430c` use the [signed checker](../experiments/checking_the_old_clauses_under_every_proposed_power_address.py) from `1f7a5a76c`. The reduced test has 25 raw rows, five address bits, a three-bit payload and one eight-hole graph. The short run columns are deliberately paired, giving a literal substitution with only one filler after each variable. This tests the support hypothesis. It does not estimate its probability on the longer independent runs. The early equations passed for all eight payloads with both encodings and both seeds. With `--full` each complete check used the payload bits one, zero, one and 1,236,892 signed variables. Both actual assignments passed every printed clause in each check. The two endpoints of each of 32 proposals were substituted symbolically as well.

| Test | Seed | Printed clauses | True address | Signed outer guard | Remaining clauses at every proposal |
|---|---:|---:|---:|---:|---|
| Product | 37 | 5,118,660 | 24 | −440882 | 69 graph and 7 payload |
| Mask on first payload bit | 38 | 5,118,670 | 25 | −23740 | 69 graph and 9 redundant negative triples |

The reduced graph and the version with redundant triples both have binary cubic rank 2930 out of 3304 and do not refute at this cap. The exponential support lower bound comes from the growing graph family. This check does not establish it on the small prints. No conclusion about unrestricted randomized computation follows from the support bound.
