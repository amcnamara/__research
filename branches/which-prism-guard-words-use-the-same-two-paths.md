# Which guard words use the same two paths?

December 13 UTC · Family 947 · Independent check of [the six-occurrence construction](two-directed-choices-at-the-six-regular-guarded-prism.md), its serial SAT image and its 49-name control. [Signed rows](../experiments/check_the_two_directed_cycles_of_a_mixed_prism_guard.py) · [Conditional count](../experiments/count_the_remaining_pools_of_a_six_use_prism_guard.py) · [Lean distances](../lean/FoldedGuardPools.lean)

**Decision.** Both directed walks are compulsory. Their graphs can be recovered from signed primary clauses after permuting names, triples and literal positions. A word may support three different path pairs. Even a unique pair can have different numbers of completions on isomorphic route graphs. Fixing the entire route assignment permits exact polynomial counting of its completions. The distribution on route assignments remains to be computed.

## Read the terminals from signs

Use the image promise with the original sign orientation. In each mixed triple the minority sign gives the head $u$ and the other two names give $`G_b(u)`$, with $b=1$ for a positive majority (red) and $b=0$ for a negative majority (blue). The clause says a head with value $b$ must have a successor with value $b$. There is exactly one head per color per site.

Outside the five lock sites, both graphs descend to terminals $A,B$. This can be checked by starting at the terminals and repeatedly adding external vertices whose targets have already appeared. In each color the source pool points into rails and route vertices. Active rails and the route DAG lead to the target pool, possibly through inactive sites that point directly to that pool. Pool indices increase up to the terminals. No terminal points to an external site. Consequently all two-cycles lie inside the five-site lock. Inspection of its ten rows gives just $X,Y$ in red and $Y,Z$ in blue. Identify $Y$ by intersection. Write $`G_b(u)-v`$ for its sole target after removing $v$. Read
```math
 A=G_1(X)-Y,\quad B=G_0(A)-Z,\quad
 C=G_1(Y)-X,\quad D=G_0(Y)-Z .
```
The blue and red rails start at $(D,C)$. While $`r\in G_0(s)`$ and $`s\in G_1(r)`$ at a pair $(s,r)$, continue to $`(G_0(s)-r,G_1(r)-s)`$. This stops at the private entrances, which cannot point to each other. If $K$ pairs passed, the construction fixes $p=K-3$ route sites and $t=(N-5-2K-p)/2$ sites per pool on $N$ names.

The last site of the exit pool $`Q_b`$ is the unique head of color $b$ targeting both terminals. The preceding site targets the last and $A$ in red or $B$ in blue. Recover earlier sites backwards by looking up each consecutive pair of targets. Inactive fillers cannot imitate consecutive targets by the estimate below. At most one pool name occurs in a route head's targets. Source pool heads and the lock have no competing pairs. Removing both pools, lock and rails leaves the route set $V$. Explore both entrances after discarding alternatives on the opposite rail, including the forced blockers. Each reachable graph has one exit to the first site of its own pool.

## Disjointness and the multiplicity test

Evaluate the ten clauses on $A,B,X,Y,Z,C,D$. If $A=B$, descent in the color of each external bit forces all external bits equal to it. In particular $C=D=A$, so the lock table forces the entire word constant. The table excludes $AB=01$. At $AB=10$ it forces $CD=10$ and permits $XYZ=001,010,011,101$. The rails propagate to both entrances, making all discarded alternatives false. Active successors must reach the exits and cannot share a site across colors.

In the serial compiler a blue traversal picks one signed arm per variable and visits every occurrence on that arm. Declare that literal false. The red traversal picks one occurrence in each clause, necessarily true, even with repetitions. Conversely each satisfying assignment, true position per clause and choice of $h$ extra arms gives one such pair. Writing $`a_C(x)`$ for the number of true positions, the number of pairs is
```math
 2^h\sum_{x\models F}\prod_{C\in F}a_C(x).
```

The following full counts $W$ include both constant assignments and exclude the separately offered physical default. Signed integers in parentheses are source literals.

| Case | Names | Disjoint pairs | $W$ |
|---|---:|---:|---:|
| Two hand-wired controls | 49 | 1 or 0 | 98 or 2 |
| $(1),(1)$ or $(1),(-1)$ | 73 | 1 or 0 | 1,010 or 2 |
| $(1,1,1)$ | 78 | 3 | 9,842 |
| $(1,1),(-1)$ | 78 | 0 | 2 |
| $(1,1,1),(-1)$ | 107 | 0 | 2 |
| $(1,-1,1),(-1)$ | 107 | 1 | 11,234 |
| $(1,1,-1),(-1)$ | 107 | 1 | 6,806 |

At 78 names with three equal literals, 8,352 active words support one pair, 864 support two, and 624 support three. Summing over supported pairs would charge 11,952 incidences for 9,840 active words.

For the last two 107-name systems exchange 45 and 46 in the original one-based numbering. The stripped graphs then agree, including the entrances, exits and shared sites. Four changed route clauses merely exchange blocked alternatives. The other changes swap these two names in the filler rows at heads 65 and 66, and separately at 88 and 89. Apply either exchange or both to the first source, leaving blockers fixed. All four systems have connected incidence, distinct scopes, six uses per name, the same one viable pair and the same active core. Intermediate exchanges are controls outside the canonical sorted fill.

| Filler exchanges | Blue pool | Red pool | $`W=2+4M_0M_1`$ |
|---|---:|---:|---:|
| Neither | 78 | 36 | 11,234 |
| 65, 66 | 63 | 36 | 9,074 |
| 88, 89 | 78 | 27 | 8,426 |
| Both | 63 | 27 | 6,806 |

Thus the attachment at `c488bd4d`, $`\neg z\lor A\lor B`$, gives $2W-1$. Only the all-zero word lacks the second extension. This particular attachment takes both terminal degrees to seven. On either marker polarity, edge membership separates the $W$ primary choices from one default, with physical XOR absorbing the polarity. We grant the parent’s equal lift factors and heat bound. The independent replay starts at signed primary clauses.

## Count after conditioning on every route bit

Fix $x$ on $V$ and require $AB=10$. The four lock extensions have identical residual clauses since $X,Y,Z$ have no external appearances. Substitute the forced rails and return zero on contradiction. Each residual clause belongs to one pool and is a unary test, part of a window of three consecutive sites, or a pair left by an inactive head. For the resulting counts $`M_b(x)`$,
```math
 W=2+4\sum_{x\in\{0,1\}^V} M_0(x)M_1(x).
```
Every assignment contributes once regardless of its supported traversals.

The inactive targets come from a sorted list with multiplicity three on sites 0 and 1 and two elsewhere. Its entry $f(r)$ at zero-based rank $r$ equals 0 for $`r<3`$, 1 for $`3\le r<6`$, and $`\lfloor r/2\rfloor-1`$ thereafter. The pair $a=f(r)$ and $b=f(r+t+1)$ has $`0\le r\le t`$. Put $`d=\lfloor t/2\rfloor`$. Both constructions have $`t\ge10`$, with equality on the hand-wired case. Substituting the three ranges gives
```math
 a\lt d,\quad a+2\le b\lt t,\quad
 b=d-1\ \text{or}\ (b\ge d\ \text{and}\ |b-d-a|\le 1).
```
Pin positions $d-1,d$ in each of four ways. Put site $i$ in column $i$ if $`i\lt d`$, and in column $i-d$ otherwise. An odd length leaves a singleton column with the missing bit fixed to zero. Every remaining inactive pair spans at most one column step. A window crossing the fold cannot retain unpinned sites on both sides. All residual clauses thus span at most two steps.

Test each clause at its last column using the previous two columns and the current choice. There are at most 16 states with four choices each. Backwards suffix counts need at most 256 transitions per column over the four pin settings and use $O(t)$-bit integers. Fix the two initial missing columns. Sum the counts over disjoint pin settings. Partition a uniform integer rank by the suffix counts for exact sampling. Combining the two pool ranks and four lock choices by mixed radix restores the full active word. This proves polynomial conditional counting and expected polynomial uniform sampling including random-bit generation. It leaves the sum over $V$ unpriced.

## Reproduction

Run the two linked Python files under Python 3.14. The first uses the pinned Lean 4.19.0 toolchain's CaDiCaL or the path in `CADICAL`. [The existing positive-hint LRAT verifier](../experiments/check_three_inversions_for_optional_joint_certificates.py) checks each proposed refutation. In each of 12 shuffled cases impose nonconstancy and then either forbid the terminal orientation or ban every possible disjoint pair. A ban is the disjunction of the blue sites and negated red sites including the pool entrances. All 24 proofs passed in the archive at `b326d65f`, using 1,997 additions and 20,163 hints. Direct branching on seven lock bits followed by unit restrictions matched the core and pool products.

The archive at `7b870fd6` checked all 53,280 ranks in 13 active fibers by separate signed-row search within each instance, rejected all 13 reversed blue starts and tested 501,446 filler pairs at $`10\le t\le1000`$. Eight further controls on 1, 7, 31 or 64 variables used one positive literal or three copies of it per clause. All 56 endpoint, interior and seeded returns passed their signed rows through 4,047 names and 962 sites per pool, with a 428-bit active count at fixed $V$.

Lean 4.19.0 at `2eaf48cf` checks `FoldedGuardPools.filler` and `FoldedGuardPools.window` with `lean --trust=0 -DwarningAsError=true lean/FoldedGuardPools.lean`. Both report only `propext`, `Classical.choice` and `Quot.sound`. They prove the pair separation and window distances. The sort, recovery, count recurrence and marker interpretation rely on the mathematical arguments above.
