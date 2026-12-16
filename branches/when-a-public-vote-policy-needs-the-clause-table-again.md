# When a public vote policy needs the clause table again

December 16, 2026 · Family 947 · `MISS` · r1861. A limit on the [committee search](covering-a-public-reader-list-on-one-sat-prefix-tree.md).

## What can be forced

The previous search tests polynomially many ways of combining $G$ public replies at each prefix. A failure on YES leaves a common cover of the readers by $`O(G/\log G)`$ forced positions. Can more adaptive combinations force a much smaller cover on every such failure?

Fix a positive integer $a$. Let $`1\le L\le G^a`$. Consider any $L$ deterministic policies for building a candidate path. At a prefix a policy has the current vector of $G$ votes, all earlier vote vectors on its path and its earlier choices. The policy can have arbitrary internal computation. Use fixed public dimensions and a common upper bound on path length. These can be built into the policies. The **list** is fixed before the table is chosen. A preprocessor reading every public bit may select any of these policies or test every returned candidate. It gets the full verifier.

For sufficiently large $G$ there is a single explicit-table SAT instance, with $G$ polynomial-time public voters, having all the following properties.

1. There is a witness. All $L$ policies fail, even with a final verification of every candidate.
2. Each individual voter has a collision. Any set of forced prefix questions and references containing conflicting pairs for **all** voters has $`\Omega_a(G/\log G)`$ distinct rows. This is sharp in order for the worst case of polynomial lists in $G$ by including the previous committee searches in the list.
3. A public solver that calculates its choice directly from the table at every prefix succeeds in polynomial time. It needs no additional input.

The second assertion concerns the prefix questions on this fixed instance. Add the $G$ individual policies and two constant reference questions to ensure separate collisions, increasing $a$ by at most one. Below $L,a$ include any such enlargement. A policy specified by its whole trajectory rule and chosen after inspection still counts as one member of the list. An arbitrary function of the clauses which changes the choice of policy **at each step** is outside the bound. Even two constant bit rules with this last permission implement the solver in item 3.

This construction prices the number of *distinct adverse programs at one size*. The data are public. There are no hidden addresses or paid probes. The policy lower bound is in terms of $G$ and the number of fixed trajectory rules. The table can grow polynomially with $L$. This does not rule out lists of arbitrary polynomial size in the **resulting print length**.

## A simultaneous choice of voters

At each node prescribe one vector $`v\in\{0,1\}^G`$. We will give the formula a public set $U$ of voters. A bit is a permitted next step if **more than** $t$ members of $U$ support it in the prescribed vector. Here

```math
t=\lceil\log_3(2L)\rceil,\qquad |U|\ge G/8^a\gt 2t .
```

Consequently some step always works. At each forced step at most $t$ members of $U$ are wrong. Every conflicting pair for voter $i$ includes at least one row on which $i$ is wrong. Give the references unanimous correct votes. At least $`|U|/t`$ distinct forced rows are necessary to cover $U$. Retaining a linear number of voters while spoiling the adaptive policies is therefore the important point.

Consider any nonempty current set $W$ of eligible voters and a rule $f$ mapping the next vote vector to a bit. For a subset $`A\subseteq W`$ call the rule robust there if on every vector its chosen bit has more than $t$ supporters in $A$. Two robust sets $A,B$ must have at least $`2t+1`$ members in common. Otherwise designate at most $t$ members of the intersection to vote zero and at most $t$ to vote one. Give $`A\setminus B`$ only ones and $`B\setminus A`$ only zeros. One reply now fails in $A$ and the other in $B$.

Grant the [weighted complete intersection theorem of Filmus, Theorem 3.1](https://yuvalfilmus.cs.technion.ac.il/Papers/AK1.pdf#page=3). This is the cross-field step. Draw $A$ by retaining the members of $W$ independently with probability $`1/4`$. Write $`d=2t+1`$. The probability of robustness is zero for $`|W|\lt d`$, and otherwise at most the largest probability

```math
\Pr[X\ge d+r],\qquad X\sim\mathrm{Bin}(d+2r,1/4),
\qquad r\ge0,\quad d+2r\le |W|.
```

Each probability is at most $`3^{-d}`$ by applying Markov to $`3^{2X-(d+2r)}`$, whose mean is one. Thus for any fixed list of at most $L$ rules the probability of even one robust rule is at most $`L3^{-d}\le1/(12L)`$. By comparing the mean $`|W|/4`$ with the maximum $`|W|`$, the probability of keeping at least $`|W|/8`$ voters is at least $`1/7`$. Choose a common $A$ meeting the size condition on which all the rules fail robustness. The witnessing vector may be different for each rule. Any further restriction of $A$ preserves these failures on the same vectors.

## Putting the failures into one formula

Start at the root with all policies, and with $W$ equal to all voters. A node stores the still active policies that took this prefix, so the prior votes and responses there are fixed. Its next response functions are determined for every possible vector. Work in at most $a$ rounds.

1. **Split where possible.** If some vector makes each answer attract at least a $`1/G`$ fraction of the active policies at a node, put it there and split the policies by their actual answers. Continue on the resulting nodes until there is no such split. This is finite since both sons are nonempty. Keep paths even if they might already be infeasible in the final formula.
2. **Constrain the remaining nodes together.** There are at most $L$ resulting nonempty nodes. At each, for every proposed vector, the majority response has a dissenting fraction strictly below $`1/G`$. Apply the simultaneous choice to these majority functions. Replace $W$ by the common retained subset and put each witnessing vector at its respective node. The majority bit there now has at most $t$ supporters in $W$ and will still have at most $t$ in the final set. Ignore every policy that chose that bit and continue only with dissenters.

Each split permanently separates two nonempty groups. A path has at most $`L-1`$ split steps and at most $a$ other active steps. Each round with survivors strictly divides their total by a factor greater than $G$, so none remain after $a$ rounds. Put $`U=W`$ at the end. Fill the tree to depth $`L+a`$ by a default all-zero vector wherever no explicit entry was made. All policies have now taken a forbidden step somewhere. Any particular policy either lost viability earlier or lost it at such a step. If it follows an individual voter, this first loss gives a wrong forced reply and hence a conflicting reference.

The table is sparse. At most $`L-1`$ splits and $`aL`$ other nodes need entries, each with its prefix and $G$ votes. The proof is existential even when the policies are explicit. Exhaustive search over subsets and vectors suffices, with up to $`2^{2G}`$ pairs per node in addition to evaluating the policies. No polynomial construction time for the adversary is assumed.

Store this table and $U$ as ordinary public parameters. A uniform circuit checks the quota on every prefix of a proposed path by lookup, addition and comparison. Fix the maximum table length as above and use ignored padding. This costs polynomial size in $G,L,a$. Compile deterministic gates by their forbidden assignments, padding shorter clauses with all signs of distinct spare names as in the [proper public compiler](testing-the-public-access-transfer-against-exact-forced-decisions.md#three-positions-suffice-at-the-count-width). Public parameter bits can be old named units with the same padding. Put path coordinates first. Every prefix that passes its earlier quotas extends because at every subsequent node one side works. Thus the actual signed next-bit trials have exactly the specified status, including on flexible and dead prefixes. Query only the path variables and complete any surviving gate variables deterministically. A public voter reads a specified vote column at that prefix, adjusted for the requested sign. The same verifier with an explicitly indexed prefix and next coordinate can also go into the [matching transfer](one-cycle-on-the-same-public-names-at-the-missing-answer.md). That compilation and this general quota argument are handwritten.

A direct public reader reconstructs the actual $U$ and counts the two supports at the node. It can therefore choose a permitted continuation immediately. The path procedure never needs to find where a failed run first went wrong. The lower control identifies why treating the choice of a complete voting rule as the last use of the clauses loses information.

## Finite signed checks

The [checker](../experiments/when_a_public_vote_policy_needs_the_clause_table_again.py) at `ba71ff456` first enumerates all 65,536 Boolean rules on four votes with $`t=1`$. Their robust families have masses 0, $`1/256`$ and $`4/256`$ under quarter sampling, with frequencies 65,472, 60 and 4. The weighted bound $`1/27`$ holds for every one.

A small two-round control has sixteen voters, split initially into two paths of seventeen policies each. Work modulo a public rotation of the voters. The first eight voters form the intermediate set and the first four the final set. The root has alternating votes. At depth one, for root choice $h$, let voters 8 through 15 and voter $h$ choose the wrong bit. Sixteen policies follow the full majority, one dissents. At depth two on the live path, voters 4 through 7 and voter $`2+h`$ choose the wrong bit. The dissenter recovers the intermediate set from the previous vector and follows its majority. That step was flexible for the intermediate set. Restriction to four forces the opposite bit. The two levels together give four different forced positions, each the only error for one of the four final voters. All four positions are necessary and suffice for all sixteen voters.

Two public XORs of the first path bit with literal parameters give the forced bits on the next two positions. Three path bits and six pinned parameters specify the entire example. This is a compact implementation of the quota table using its exact truth conditions. On all 64 settings of the parameters every one of the 34 policies fails. On two settings the checker reconstructs the public parameters from the original signed rows and executes the direct choice at all five live prefixes in both signs. The 40 complete trial checks use 17,799 lifted names and 69,607 active clauses. Padding with the first two path names initially duplicated a gate scope, invalidating a row-list equality check. The signed version uses the second and third names to keep the scopes distinct.

[PublicVoteIntersection](../lean/PublicVoteIntersection.lean) proves the intersection and support inequalities in Lean 4.19.0 at trust zero, using only `propext`, `Classical.choice` and `Quot.sound`. The measure, tree and assembly arguments are outside the formal check.

```sh
python3 -B experiments/when_a_public_vote_policy_needs_the_clause_table_again.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/PublicVoteIntersection.lean)
```

The closest learning comparison is [Alon, Hanneke, Holzman and Moran, Definition 9 and the majority construction before Theorem 15](https://www.cs.tau.ac.il/~nogaa/PDFS/PCC.pdf#page=12). A total completion of a partial function fixes the same prediction whenever a vote vector recurs. Here the policy may remember the entire path, and a branch which was feasible before the next restriction can disappear. Standard mistake feedback would identify a particular loss. The SAT verifier supplies only the final check. The comparison with partial concept disambiguation, expert advice and intersecting families establishes no independent priority claim. **`MISS` remains open** for the actual public algorithms.
