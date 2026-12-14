# Reading the variable word at odd public selector prefixes

Use a public proper ternary SAT formula with the [ordinary selector blocks](pinning-field-symbols-in-every-fiber-of-the-public-selector-tensor.md#which-lists-to-use). A variable block has two labels. A clause block has the seven allowed records. Test the **variable bits** of a normalized table even when several clause records have odd coefficients. If a clause is false, condition on one of three odd records of that clause.

**Rank guarantee.** Let $T$ be any legal normalized binary tensor at order $`d\ge2`$. Write $`r_i`$ for the binary rank across its first $i$ slots versus the remaining $d-i$. A deterministic search returns a satisfying assignment if for some $`1\le i\le\lfloor d/2\rfloor`$,

```math
                    r_i < 3^{i-1}(2d-4i+3).
```

At order twenty the first-rank condition is $`r_1<39`$, sharp for this search. The middle condition is $`r_{10}<59049`$. The algorithm needs only individual moments through order nineteen. [The public code](../experiments/odd_prefixes_on_public_sat_selector_moments.py) gives unrestricted elimination as one possible starting rule and a separate compressed rule for small components behind a fixed hub. There is no guarantee that unrestricted elimination finds such ranks.

There is also a growing connected comparison on the **same chosen tensor**. Even when every sequence of eighteen linear contractions fails to reach rank one and the encoded density exceeds $0.49$, one branch can return a literal satisfying word. The comparison uses the first separating clause to order the record indicators. Ordering by the full local variable tuple changes the start. These formulas are easy once their small cells are known.

## The odd records

For a list $P$ of singleton labels let $m(P)$ evaluate $T$ on $P$ padded with copies of a block total $`\tau`$. By symmetry, conflict zeros and equal block sums, a repeated label can be replaced by $`\tau`$. Work at prefixes of length at most $d-2$ with $m(P)=1$. In each variable block the two values $m(P,x=0),m(P,x=1)$ have sum one in the binary field. Read their unique one and check the literal formula under those values. If it passes, build a fresh selector from the verified assignment.

If a clause fails, list the clause records $a$ with $m(P,a)=1$. The list has odd length. For each of the three variables $x$ and each bit $b$,

```math
   m(P,x=b)
        =\sum_{a:\,a(x)=b}m(P,a,x=b)
        =\sum_{a:\,a(x)=b}m(P,a).
```

For the first equality expand by the clause block, for the second by the variable block and use conflicts. The two free slots here are important. One odd record would therefore be the candidate assignment on the whole clause, impossible since only satisfying records appear. At least **three** records are odd. Take the first three in a public order. Each gives a new prefix of mass one.

Expand all three possibilities through depth $`\lfloor d/2\rfloor-1`$. Thereafter try just the first odd child on each path. Check assignments through depth $d-2$ inclusive and stop at a verified word. If none is found, decline. At order twenty this takes at most

```math
                   \sum_{j=0}^{18}3^{\min(j,9)}=206671
```

word trials. The first-rank criterion alone needs only one path. A trial reads one bit per variable and up to seven record bits. Its work is polynomial in the written formula and the cost of these lookups.

## Why failure costs rank

First take a normalized residual tensor $A$ of order $`s\ge2`$. At a failed word each odd record contributes a unit diagonal entry to the first-axis matrix restricted to that clause block. Use columns containing the record itself and $s-2$ block masks. The off-diagonal entries are zero. Thus at order two failure costs rank at least three. At higher order, contracting on a chosen record gives a child whose first-axis column span is contained in the old span. The two coordinates of its unchosen odd siblings now vanish identically. Those two coordinates were independent on the old span by the preceding identity minor. Hence the rank drops by at least two. Failure along one full path costs at least $3+2(s-2)=2s-1$.

For the $`i`$th split, index the $`3^{i-1}`$ prefixes of depth $i-1$. On each side of the split fix those initial indices and leave the remaining slots free. Distinct prefixes first diverge at different labels of one block. All off-diagonal blocks vanish. Each diagonal block is the first-axis matrix for $T(P,P,-)$ of order $s=d-2i+2$. Replacing duplicates by total masks shows that this tensor is normalized. Its lookups along the further path, for every length it needs, agree with the ones used by the search at $P$. Under failure each block therefore has rank at least $2s-1$. Adding gives the claimed bound. No positivity hypothesis enters.

For the middle split at even order one may also index by leaves at depth $d/2$ by adding one more odd choice to the unsuccessful nodes. Pairing two different leaves gives zero, while a repeated leaf has value one. [OddSelectorLeaves](../lean/OddSelectorLeaves.lean), `d2d671fb`, checks independence and the dimension inequality of this identity minor given the pairing. The identification with moment entries and the rectangular rank descent are mathematical arguments above. The earlier [real prefix argument](decoding-low-rank-boolean-prefix-moments.md) uses positive conditioned events and a binary tree. Here nonzero binary mass survives, and a failed *clause* gives three children. The [small-rank contraction test](which-public-selector-pivots-give-the-first-verified-address.md#a-stronger-dense-threshold) works even with a nonzero unnormalized tensor, using first rank below $d$ and a separate dense descent. Our bound uses the extra normalization and is an assignment test.

## Public starts and costs

[The entry `unrestricted`](../experiments/odd_prefixes_on_public_sat_selector_moments.py) uses the full binary equations. Run [Space](../experiments/check_protected_offsets_by_full_binary_prism_tensors.py) and project the normalization and the square-free moments to an ordinary linear basis. Test total one and, in increasing degree then lexicographic order, prefer zero for each moment if still feasible. Reversing the degree order is an option. Any repeated spelling of a square-free moment gives the same value by the block identities. Thus the [zero-first elimination](../experiments/sparse_public_pivots_for_a_first_verified_prism_pair.py) of `0c9a00be` suffices. There are at most $L^d$ symmetric coordinates before contraction for $L$ labels, with polynomial work by elimination and a polynomial NO clock at every fixed $d$. An empty space or exhausted search declines. It is possible to decline on YES.

For the growing controls [`public`](../experiments/odd_prefixes_on_public_sat_selector_moments.py) gets a signed integer array, no supplied partition. Check the first four clauses have a common first literal and all four signs on names two and three. Set variable one to satisfy that literal, the two unused padding values to zero. Write $H$ for the opposite literal, now false. Each subsequent row uses this hub first. In order, group consecutive rows sharing a non-hub name with the current group, checking that the private names form successive disjoint intervals, that there are at most four names and eight rows per group, and that one of the actual rows distinguishes all satisfying private states. Empty cells or failed checks cause refusal.

Restrict to this public chart. Enumerate its local domain of at most sixteen states. Prioritize the binary variable labels, in order with value zero first, then each row's actual private pair indicators in lexicographic pair order. These use a fixed hub and actual records. A missing unsatisfied record acts as zero. Take the zero-first answer of total one on each local domain and use the product of these odd lists. This specifies a normalized legal moment tensor by XOR over all selected product words. The computation needs no global enumeration. It also agrees with [the product elimination argument](which-public-selector-pivots-give-the-first-verified-address.md#the-first-pivot-choice) in either subset degree order, using our local indicator order. Indeed, keep the first independent local functions. The earliest function outside each preceding span is part of that basis. Tensor products of the bases give the first independent functions on a cell subset. Total has a last nonzero basis coefficient in each cell. Setting the evaluation to one on that index alone, and to zero elsewhere, minimizes the local list. The product of these answers does the same for every subset, simultaneously satisfying marginalization.

For clarity, one can see the last assertion on a single subset by ordering the **basis products** lexicographically. All dependent functions at any stage are combinations of earlier basis products. Total one precludes setting every basis product through the last in its expansion to zero. The product assignment puts its one precisely there and sets all other basis product values to zero. Compatibility of these individual minima makes the order of subsets immaterial.

In the full public guard, fix the outer mode and pigeon bits to zero, the test input to the required sign and the fresh padding to zero. In each old clause the first literal uses the hub. Set the split gate to the complement of this literal. Both split clauses depend on at most one cell and the right clause contains both private entries and the fixed gate. A queried old indicator is therefore a genuine label there. The unconditioned constants remain valid in all odd conditionings. This is a restriction of the original equations and makes no assertion about the pivot of the unrestricted expansion.

Cache the private masks. A prefix intersects a cell's retained list with the corresponding pair indicator. The variable readings are just XORs of the surviving odd lists, including for untouched cells. The code records the failed cells once and updates the first failure across touched and untouched cells. Finally check every written clause. Loading and verification are linear in the number of rows on this bounded chart. There are at most $`O(d3^{\lfloor d/2\rfloor})`$ trials of bounded-depth prefixes. Charging a fresh scan on each trial would also be polynomial for fixed $d$.

In either implementation, on a literal success build the [public guarded selection](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md#deciding-whether-there-is-a-pair) and encode **its power**. The one-percent support has density at most $`649/2^{20}`$. Apply [the half-chain split and both verified calls](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) of `5ce4818e`. This uses polynomial time in the input size at fixed order, including all written positions. The returned assignment has deterministic success on the stated rank promise for the chosen public table. Refusals give no negative SAT decision. Existence of some suitable table is insufficient since every genuine assignment already gives one of rank one.

## Exact first-rank boundary

Use $n$ cells with private pair $y,z$ and clause $`(H,\neg y,\neg z)`$ per cell after the four hub clauses. Their retained states at variable priority are $00,01,10$. The XOR $11$ fails. One odd condition fixes one cell, leaving every other state list unchanged. Thus the first successful depth is exactly $n$, and the declared rule fails for $n=d-1$.

In the first-axis column span, the three indicator directions of a cell have a common total across cells. Hence rank is at most $1+2n$. The reverse inequality already holds on the first two slots filled out by totals. The constant and the two-dimensional even subspace of functions on each local three-point list are mutually orthogonal between different summands under product parity. Each summand is nondegenerate. The cell record indicators realize these functions. More generally, products using the even spaces on at most $i$ cells give the entire row space for $`i\le d/2`$ with the same nondegenerate pairing on each summand, so

```math
             r_i=\sum_{j=0}^{\min(i,n)}\binom{n}{j}2^j.
```

The upper bound uses locality of each label, and products of fewer than $i$ factors are padded with totals. At $n=19,d=20$ the first rank is 39 and all 206671 trials fail. The earlier [coded contractions](which-public-selector-pivots-give-the-first-verified-address.md#the-exact-limit-of-linear-contractions) already solve this particular instance. At $n=18$ the first rank is 37 and one path succeeds at the final available depth.

## A variable assignment beyond the rank-one test

Keep just one of the preceding bad cells and take $n-1$ cells of another kind, each with names $y,z,u,v$ in that order and the five rows

```math
 (\neg H,u,v),\quad
 (H,y,u),\quad (H,\neg y,\neg u),\quad
 (H,z,v),\quad (H,\neg z,\neg v).
```

Here $u=1-y$ and $v=1-z$. The first row separates all four states and is satisfied by its first literal. After prioritizing variables, the preferred variable vector is $1100$. The two odd representations with these coordinates are the singleton $1100$ and the other three states together. Indeed the total and the two independent variable indicators have rank three. In the first row the $uv=00$ indicator comes first, so the zero-first rule chooses the three states. Their XOR $1100$ satisfies every local row. This would change if the indicator order were lexicographic in $y,z,u,v$ instead of the actual first separating record $u,v$. The archived `chart` for a single private scope per cell declines these multiple scopes. This test uses the explicitly extended public chart above.

Initially the variable word fails one clause. After fixing an odd record in that clause every cell passes. In every new cell the answer is **outside** the retained three states. The other record moments still describe that three-term sum.

By [the orthogonal-units argument](which-public-selector-pivots-give-the-first-verified-address.md#the-exact-limit-of-linear-contractions) at `3fce8688` this same product table cannot yield rank one after $s=d-2$ linear contractions if $`n\ge2^s`$. Its hypotheses hold on the expanded labels. Each label depends on at most one cell and each cell has a block distinguishing its states. To spell out the dimension cost, along any successful path the $s$ mask responses on a product selection sum the local response vectors in the group of $s$ bits plus a constant. In the binary group algebra let $`P_i`$ be the sum of basis elements of those vectors over the retained states at cell $i$. Then $`P_i^2=1`$. Reading the required syndrome coefficient after multiplying by all $`P_i`$ gives a linear functional $`\lambda`$. For one retained state $a$ at cell $i$ write $`U_{ia}=P_i e_{v_i(a)}`$ using its response vector $`v_i(a)`$. Multiplication by this element pins the cell to $a$. Two such elements at different cells pin both.

A nonzero rank-one outcome would be a genuine selection square. It would have $`\lambda(1)=1`$, and in each cell some retained state is omitted. Let $`U_i`$ be its pin. Then $`\lambda(U_i)=0`$, $`\lambda(U_iU_j)=0`$ at distinct cells and $`\lambda(U_i^2)=1`$. The $n+1$ elements including the unit would be independent in dimension $2^s$. This contradiction applies also to adaptive choices by fixing the realized path. A rank-one success at a higher residual order could be completed by totals.

Consequently [the dense lower bound](which-public-selector-pivots-give-the-first-verified-address.md#a-stronger-dense-threshold) applies to this very table. With $`p=\prod_{j=1}^{20}(63/64)(1-2^{-j})`$, its relative encoded weight is at least $`(63/64)649p/(1+1298p)>0.49039`$. It cannot be the target of a [count approximation](recovering-a-sat-selection-with-a-fixed-fraction-of-missed-chains.md) using $9/25$ coverage and $`10^{-8}`$ misses, since even the summed deficit exceeds the allowance. The verified variable assignment supplies a different, rank-one table and therefore sufficient counts. This is a separation of tests on a fixed start. Directly taking one valid state independently in each cell also solves these inputs.

## Replays and limits

Run `python3 -B experiments/check_odd_prefixes_before_generating_a_public_pair.py` with NumPy at `88b66451`. The [clean archive replay](../experiments/check_odd_prefixes_before_generating_a_public_pair.py) passed.

* At order three the full equations for two disjoint triples give eight trials over signs and degree directions. Three returned on the initial word, four after one branch, and the two negative clauses in increasing degree declined. All eight forbidden corners of a single triple refused at order two.
* In the two-cell case with one cell of each kind all 64 single-form descriptions gave zero, three, four, five, six or nine surviving joint atoms. None left one atom as a rank-one matrix would require, because the two distinguishing record blocks read their joint atom indicators. One odd step returned a genuine word on both signs. A closed cell and a malformed pin were rejected.
* At $n=262144$ each signed input contained 1,310,720 original clauses on 1,048,577 variables. The unmarked variable word missed one row, then the returned assignment missed zero on both signs. The script scores every literal separately and prints the assignment hashes. All $n$ local lists had size three. The $3^n$ products, full encoder and its physical checks are priced analytically.
* Separately project each recovered hub bit onto the two alternatives of [the shortened physical layout](../experiments/check_sparse_public_starts_and_the_last_decodable_selector_cell.py) at `82979f67`. Both alternatives pass the public syndrome check. For hub zero the left split weighed 327680 and the companions weighed 371202 and 371200 for the two signs. For hub one the weights were 270336 and 306240 or 306242. On 3,144,952 physical rows and threshold 393119, all eight calls returned verified at the first cut. This projection tests the calls only. It does not enforce the other million source bits.
* The Lean tests used Lean 4.19.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Set `d` to the absolute path of the archive's `lean` directory and run `lake env lean --trust=0 -DwarningAsError=true --root="$d" "$d/OddSelectorLeaves.lean"` in the pinned math workspace. The clean build passed and `independent_leaves` and `count` each reported `propext`, `Classical.choice` and `Quot.sound`.

The result leaves the public construction open on arbitrary YES formulas. A uniformly successful polynomial procedure giving any verified pair with inverse-polynomial probability on every YES would already have the [SAT decision consequence](verifying-a-public-pair-without-a-supplied-lift.md#clocks-and-the-decision-reduction).
