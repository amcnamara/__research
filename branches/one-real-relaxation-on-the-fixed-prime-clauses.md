# One real relaxation on the fixed prime clauses

The [fixed prime compiler](choosing-the-first-public-pair-on-a-fixed-prime-matrix.md) preserves the source local assignment relaxation **at the same level from nine onwards**. An arbitrary numbering, gauge, origin and disjunction order are allowed. At level four the compiled relaxation is feasible even for the eight clauses forbidding every word on a triple.

Applied to the [bounded degree switched pigeonholes](how-many-native-field-totals-detect-the-missing-pigeon.md#an-expander-with-every-proper-set-matchable), the level-nine relaxation forces the entire signed word, helpers included. The [binary pin degree](the-degree-of-a-false-pin-after-the-fixed-prime-thirteen-compiler.md) on those same prints grows at least as the cube root of the print size. This is a comparison of proof systems. The [public reader](choosing-the-first-public-pair-on-a-fixed-prime-matrix.md#returning-to-numbered-clauses) can already expose the Boolean source, where [a trial and Hall comparison](real-capacity-at-both-branches-of-a-hidden-public-switch.md#read-and-price-the-occupied-choices) work.

## The relaxation

Write $`L_k(F)`$ for the local marginal polytope on the Boolean variables of $F$. Use one nonnegative distribution on each set of at most $k$ names. Require normalization, agreement on deleting any one name, and zero mass for each forbidden clause corner on its scope. Include pins when specified. We use this explicit convention for the Sherali–Adams assignment tables. A word gives point masses.

On a received proper ternary formula with $N$ names solve this rational LP just once. Infeasibility refutes. Read the unary distributions, and if deterministic, verify the resulting full word on every clause. In other cases the reader may decline. Use any exact polynomial-time LP algorithm. There are at most

```math
                   \sum_{j=0}^k 2^j\binom Nj
```

entries and at most $`k+2`$ constraints per entry plus the input rows. The coefficients have constant bit size. Conditioning below is in the proof of what **every feasible solution** satisfies. The algorithm never guesses pins, locates the reference sites, or constructs a quotient.

## Why nine raw names suffice

Use the [actual signed printer](../experiments/check_signed_joint_pins_on_five_parallel_planes.py) in `formula_with_offsets`. A letter at a group is selected by one signed Boolean literal, after accounting for the origin. Each group has thirteen literals, pair exclusions padded by a common zero literal, and an at-least-one chain of eleven ternaries with ten private wires. Seven corners fix the pad triple, so any positive pair in a group selects at most one letter. Each forbidden three-letter tuple has its own ternary.

A positive event on up to six named indicators extends to a positive choice of letter at another group. Indeed intersect each of the eleven chain clauses with the event. This uses at most nine raw names each time. The event mass is bounded above by the sum of its intersections with the three satisfying literals of that clause. Adding these inequalities cancels the complementary occurrences of every private wire, leaving one copy of the mass bounded by the sum over letters. Equivalently propagate the inequalities from the last clause backwards. [PositivePrintedSelector.extension](../lean/PositivePrintedSelector.lean) checks the latter argument for arbitrary length after clearing denominators. The positivity argument works over the reals as well.

Consequently the support on at most seven distinct groups is downward closed, obeys every covered window, and extends one group at a time through size seven. Only positive events of selecting particular letters are needed. No joint distribution over all thirteen indicators was assumed.

### A finite support computation

One reference block has groups $`1,\ldots,23`$ and the 63 rows of [the reference](choosing-the-first-public-pair-on-a-fixed-prime-matrix.md#a-rigid-reference-with-unused-pairs). Let $A$ be the first seven groups and take the other two octets separately. Every pair in an octet has a row with exactly one group of $A$, given by bitwise XOR of the pair indices. All triples within $A$ in the reference are enforced.

Start with all assignments to $A$ obeying the internal rows. Maintain a superset $R$ of the positive assignments. Select four positions of $A$ and partition $R$ by their joint values. For each key, let $`D_i`$ consist of the values at $i$ in that part of $R$.

1. For each edge $`j,k`$ of an octet, admit a pair of letters if its row accepts some letter in $`D_{j\oplus k}`$.
2. Delete a pair if for some third index of this octet there is no letter supporting both incident pairs. Repeat to stability. An empty edge rejects the key for all of $R$. Apply the test to both octets.

A positive key extends to a positive pair on every edge. Any such pair with the key can extend to its row's group of $A$ if that group is missing. Drop the two octet names and extend the resulting partial root to all seven positions. This proves membership in the required $`D_i`$. The pair also extends to any third octet index with the key still present. Thus deletion never touches a pair positive with the key. This proves the invariant at every pass. The full seven-letter event on $A$ is never extended to an eighth group.

The [finite checker](../experiments/filter_the_prime_reference_by_four_positive_letters.cpp) reads the actual `anchor()` coefficients. A mask uses bit $i$ for position $i$. The initial count is 78,125.

| Mask | Keys tested | Root assignments retained |
|---|---:|---:|
| 240 | 19,127 | 28,707 |
| 204 | 16,543 | 1,489 |
| 170 | 1,211 | 13 |
| 150 | 13 | 1 |

The survivor is zero. With these singleton domains, the same deletion on each octet leaves precisely the zero pair on each of its 28 edges. Indeed every positive octet pair extends to the forced root position, and to each third index, now without a key. Every positive singleton extends to a pair. Thus every reference group has only the zero letter, selected with probability one by the chain inequality. The same key screen starting with any three positions instead retains all 78,125 roots. This last check concerns the screen alone.

## Projection and lift

Given a source $F$ on $`n\ge3`$ names, denote the raw print by $G$. Choose the one-letter selector of one copy of each source bit, in its true polarity. For $`k\ge9`$ projection of $`L_k(G)`$ to these representatives **equals** $`L_k(F)`$.

With the references fixed, the two restriction rows leave just letters zero and one in each copy. The other indicators have probability zero. The two remaining events are disjoint and cover probability one by the chain inequality. Each link in a cycle forces the inequality between its two copy bits because the third site is fixed. The cycle of marginal inequalities forces equality of the probabilities, hence almost sure equality on each link. Agreement propagates using triples containing an initial bit and a consecutive pair.

The active ternaries on Boolean copies forbid exactly the false corners of the source. In each, substitute representatives one at a time, using at most four-bit distributions for the old triple and one replacement. This proves the forward inclusion. The projection inherits all marginal equalities directly, even at size $k$.

Conversely every raw bit is assigned as a constant or a function of one source bit by the deterministic lift. In an ordered group with selected position $j$ numbered from zero, wire $i$ is true precisely when $`j\gt i+1`$, before reversing the signed gauge. Each raw table can therefore be formed by pushing forward the corresponding source table on at most the same number of names. This commutes with deletion, obeys the chain and exclusions, and satisfies every tested window by the [compiler identities](choosing-the-first-public-pair-on-a-fixed-prime-matrix.md). The same proof transports pins on representatives.

In fact conditional on either positive value of a representative its entire group of copies has deterministic unaries. In a chain with one selected position, the false prefix forces its wires forward and the false suffix forces them backwards. Conditioning on the representative uses just one extra name per clause. Thus all helpers too agree almost surely with their lift functions, and replacing them one by one recovers every marginal through level $`k-1`$. In particular deterministic source unaries force **all** raw unaries.

Uniqueness of the top tables would be stronger. Take nine unconstrained source variables with the independent fair law at level nine. On the print, replace just one table of nine nonrepresentative copy bits of distinct variables by the uniform even-parity law. All proper marginals stay identical. The representative projection does not see that change.

## What four names miss

On any four groups at most one row is contained, since distinct rows share at most one group. On each set of at most four groups use independent uniform letters if no row is contained. Otherwise use the uniform law on its $`5\cdot13^2`$ legal triples and an independent uniform fourth letter if needed. Every pair marginal of a row is uniform since each coefficient is nonzero. This proves consistency, including deletion to a triple carrying the row. Lift to raw bits by the ordered chain functions of individual letters, fixing the pads. It gives $`L_4(G)`$ for **every** center choice. The reference selectors remain fractional. The minimum sufficient level between five and nine is open here.

## The wrong switch and the public pair

Use the switched source in the [binary degree comparison](the-degree-of-a-false-pin-after-the-fixed-prime-thirteen-compiler.md). Write $s$ for the switch and $`a,b,c`$ for a pigeon's choices. The pad is fixed to zero. The local law on these bits and the private split bit $y$ satisfies

```math
                 a+b+c=s,\qquad y=s-a
```

pointwise by the four split clauses, implications and exclusions. Condition on $s$ being one if it has positive probability. Each pigeon then contributes expected occupancy one. For each hole take the joint law of its at most five incoming bits with $s$. All pairs are excluded, giving expected occupancy at most one. Summing the same marginals on both sides contradicts more pigeons than holes. Hence $s$ is zero almost surely, and the preceding equations force all other bits to zero. The proof also fixes all cells with bounded hole degrees of this size and all [joining and optional bits](how-many-public-monomials-survive-before-the-first-verified-pair.md#switches-that-survive-bounded-degree) that imply their switches. Applied at level nine this fixes the full raw word without a branch. A wrong pin makes this same LP infeasible.

The five-plane [sparse closure argument](conditioning-a-common-prime-closure-at-the-original-site-budget.md) has a different hypothesis. The 63 reference rows already occupy just 23 sites. The [signed quotient and Hall procedure](real-capacity-at-both-branches-of-a-hidden-public-switch.md) bypasses this LP and can handle large cliques directly. For the first public pair grant the [existing two-call transfer](choosing-the-first-public-pair-on-a-fixed-prime-matrix.md#the-original-two-calls) on the verified word. At fixed order twenty it charges the address expansion and both verifications. This gives no word on an arbitrary satisfiable source whose local tables remain fractional.

## Replays

Run `python3 -B experiments/check_unbranched_marginals_on_the_prime_host.py` with the existing Python dependencies and a C++17 compiler. It runs the four-key computation, checks all signed clauses of both three-variable files against the four-site law and agrees with the earlier raw reader on the 1,084-bit positive word. The two 197,526-row files differ by one center. The all-zero relative lift fails one clause on the contradictory file. It tests both public signs on one address sample each and the earlier capacity reader on the exposed 13-, 26- and 50-pigeon examples. The tests use finite certificates. The full level-nine LP and the giant address arrays were not materialized.

The chain check uses `lean --trust=0 -DwarningAsError=true PositivePrintedSelector.lean` under the pinned Lean 4.19 toolchain. The three printed declarations use no axioms. The finite reference computation and the LP projection proof are separate from that formalization.
