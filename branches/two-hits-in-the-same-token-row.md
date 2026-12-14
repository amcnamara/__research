# Two hits in the same token row

**Intersecting two closed neighborhoods recovers every token and both capacities from numbered observations.** On this family the component search merges partners and every single neighborhood contains a foreign hit. Even the real tests on both markings are silent on supports of at most $k+13$ sites, including arbitrary repetitions in their natural ranges. A full signed sum has a useful different behavior. The index of the first surviving integer measures the exact number of ordinary groups whose signs must change.

## A matching between two lists

Retain the [separate charge systems](one-decisive-direction-across-disconnected-demand-groups.md#instance-and-the-received-information) with $`m\ge3`$, $k=15m$ and $n=2k+13$. The root has 43 sites. Each of the other $m-1$ groups has thirty. Complement the links on any subset of ordinary groups while leaving the projections on the fixed literal names alone. Use the same marker, prescribed syndrome and budget. As before, all references to signs in the token constraints use their own orientation.

[Print](../experiments/check_the_conflicts_of_paired_demand_rows.py) $k$ pairs of tokens, one token per sign in each pair. Partition the first $2k$ sites into $k$ disjoint pairs. For each token pair omit its own two positions and retain every other destination. Give each token a private order with the disjoint prefix equations, compulsory last choice, signed site implications and same-sign collisions as before. The permutation $`\pi`$ swaps the two positions of every omitted pair and rotates the last thirteen sites in one cycle. It preserves each destination list.

For every positive choice $i$ forbid its negative partner from choosing $`\pi(i)`$. These are $k(n-2)$ new padded clauses, one incident to each hit. Each links distinct sites. The construction has $`L=\Theta(m^3)`$ diagonal labels from the ordinary same-site collisions. The previous degree allowance $`32+4\,\mathrm{bitlength}(k)`$ still suffices. There are $2k(n-2)$ leaves, fewer prefixes, at most $`2n\binom{k}{2}`$ usual collisions, the stated extra pairs and only linearly many fixed module clauses. With the side-ten modules and the original five free segments this gives $`64L<2^{30+4\,\mathrm{bitlength}(k)}`$.

### All counts in the interval can be used

For **every** assignment with $k$ through $k+13$ positive bits, first match the positive tokens into positive sites. Then match the negative tokens into negative sites, deleting the single position that would violate each new exclusion. Each row loses at most three choices, each site at most two because $`\pi`$ is a permutation and the positive hits are distinct.

To see that both matchings exist, consider $u$ remaining tokens of a sign with at least $u$ sites. If each row loses at most $a$ and each site loses at most $b$, any nonempty set of at most $u-a$ rows has enough neighbors, and a set of more than $b$ rows meets every site. Here $`u\ge a+b`$ suffices. Even prescribing two compatible hits in advance works. Reserve their destinations, remove the forbidden sites of any already fixed partners and proceed as above. In either stage there are at least $k-2$ remaining tokens. One can also avoid a further two individual hits and prescribe signs on two more sites by the same slack. In particular the only incompatible choices at different sites are distinct choices of one token or a forbidden paired hit.

This proves that the original real interval is exact for the token part. The honest endpoint assignments with fifteen positives per ordinary group and $`15+13\kappa`$ at the root extend to full words, where $`\kappa`$ is the fixed sign. At the wrong mark the total would have residue fourteen modulo fifteen, impossible in this interval. The [separate exact projections](one-decisive-direction-across-disconnected-demand-groups.md#the-exact-two-field-projections) still follow using the same within-group swaps. All placements just proved possible have the [real local witnesses](one-decisive-direction-across-disconnected-demand-groups.md#keeping-the-real-constraints) at either mark. The new token tests have deterministic readings in these witnesses. The possible defects stay in the independent tori.

## Untyped acquisition

For the [two-sided multiplicity test](finding-the-shared-demand-support-after-the-numbered-labels-are-shuffled.md), take a uniform distribution on the legal destination injections, filling spare signs independently and fairly. Every site has fair sign. Exchanging the two signs and reflecting the thirteen-cycle preserves this law because reflection conjugates $`\pi`$ to its inverse. This operation fixes the first $2k$ positions, and rotations make the last thirteen equivalent. Each hit has mass below one half. For a fixed token all the other two-site pairs are interchangeable with their associated token pairs and admit their own swaps. The last thirteen sites are interchangeable by rotation.

A site therefore has $k$ copies per polarity on the first $2k$ sites and $k+1$ on the last thirteen, counting the literal and the link records. Here is why extra conflicts preserve the [previous classification](two-token-capacities-after-every-prefix-is-shuffled.md#why-the-components-are-the-actual-tokens).

* The incidence between two tokens' possible destinations loses the equal positions and at most one matched forbidden position per row or column. All other pairs extend by the matching proof. This incidence is connected, so proper single-token events cannot coincide across tokens. The prefix multiplicity bound remains five.
* In any extra exclusion a selected leaf record gives the leaf event itself. The other viable record avoids the two indicated hits. This event depends on both tokens. Two distinct avoidance events differ by prescribing one hit of one test and avoiding the hits of the other. The same argument handles an old same-site collision against a new paired exclusion. An avoidance never fixes a site sign, since either sign can be placed there by other tokens.
* Link records selecting a sign without the hit have mass below one half. The complementary sign is just the indicated site polarity. The color and control bounds are unchanged by conditioning on these placements. The same one- and two-owner extension laws apply after permanent binary fixing.

Thus the threshold of sixteen still finds exactly the site pairs. For the signed row search grant the [numbered table entrance](finding-the-shared-demand-support-after-the-numbered-labels-are-shuffled.md#actual-inputs-and-two-proposals). Restrict to live positive labels forcing a unique site and bit. Join them at distinct sites if a binary path excludes their simultaneous selection. Nonisolated labels are precisely copies of the hits. The previous propagation argument still applies, with the one additional possible incompatibility proved above. Each such incompatibility is a directly printed exclusion. For the converse, a hit together with an avoidance at another site, or two nonleaf events on distinct sites, has a joint extension by the matching and two-owner arguments.

Collapse labels of a common role and identical open neighborhood. Distinct tokens at the same site can be told apart by a choice of the first token at a third site, avoiding the one possible partner. After this step the graph is a disjoint union of cliques for single rows together with a perfect matching **between** paired cliques. Each clique has $n-2$ vertices.

### Why two suffice

The whole-component reader has conflicting bits on each represented site. A single closed neighborhood adds a foreign vertex to its row, even duplicating a site. The [two-hit reader](../experiments/two_neighborhoods_for_anonymous_demand_capacity.py) at `bec70a4c` intersects the closed neighborhoods of each adjacent pair.

* For two vertices of a single row, the two foreign neighbors are distinct and outside the row. The intersection is exactly that row.
* For two from different rows, they are partners and the intersection consists of just the two vertices.

Retain distinct intersections of size at least three that are cliques on distinct sites. This gives precisely all $2k$ rows. The [existing checked path](../experiments/signs_and_capacities_from_overlapping_token_lists.py) still requires common implied labels, unit mass, a common orientation and all the relevant same-site exclusions. The site graph is connected. Thus the selected directions certify both integer capacities, including the earlier rounding tolerance, and verification at both primes decides the mark. Failures to recognize the family are inconclusive. The procedure uses polynomial time on all written inputs.


## Both markings, arbitrary integer queries

Consider the earlier [restricted Gram interface](when-every-partial-gram-count-hides-the-demand-signs.md#precisely-what-is-hidden). Again the observations given initially are the exact projected equations on fixed literal representatives, without the untyped token tables. Give the algorithm **both** markings and allow every integer in a query's reduced Boolean range, including totals outside either modular list. A query chooses integer coefficients on sites, reduces aliases and complements to one coefficient per site and a known offset, and adds one real total equation at a time. There is no repetition limit. The output is every survival bit in the chosen range. The number of sites touched is the number of nonzero coefficients. The algorithm does not receive solver trajectories or a vector of joint equations.

For support size $`u\le k+13`$, every assignment on these sites extends to some full assignment of weight $k$ through $k+13$. Each sign has been prescribed at most $k+13$ times. The matching argument and the two real witnesses therefore apply. In particular both endpoints of the weighted range pass. Their convex combinations give every intermediate real value, hence every integer survival bit is positive. This holds even at the wrong mark. For $`m\ge4`$ it defeats all three [two-group tests](when-every-partial-gram-count-hides-the-demand-signs.md#three-ways-past-this-restriction), including the honest trial at 15 or 58 and the doubled trial at 29. On any given support of this size, even testing joint equations finds the Boolean cube in the projection of the real relaxation.

This exact silence threshold is sharp. With $k+14$ sites whose queried signs all agree in the hidden coordinates, the endpoint zero would require $k+14$ opposite signs. The real upper capacity rules this out even with diagonal tolerance, using that each of the other site marginals is at least $`-\gamma`$ for $`\gamma=1/(2(L+1)^2)`$ and the same column losses as below. Reverse a group meeting that support and leave another represented group fixed. Both signs now occur and the endpoint is attainable. This only separates two choices, without locating an arbitrary hidden orientation.

### A missing fraction matters

Let ordinary link reversals be independent fair bits. A fixed query with $u$ sites gives an endpoint assignment and its complement. Let $a$ be the number of positives in the first endpoint, in actual link coordinates. If both $a$ and $u-a$ are at most $k+13$, the entire range survives by the preceding reasoning. Write $`2a-u=c_0+\sum_{j>0}c_j\sigma_j`$, with $`|c_0|\le43`$, $`|c_j|\le30`$ and independent fair signs $`\sigma_j`$ from the hidden reversals. The event of any failed count requires

```math
         |2a-u|>2(k+13)-u=n+13-u.
```

If at least $`h>30`$ sites are missing, the probability of this event is at most

```math
                 2\exp\left(-\frac{(h-30)^2}{1800(m-1)}\right).
```

Indeed $`\cosh z\le\exp(z^2/2)`$ termwise by the series. Multiply the exponential moments, bound the sum of squares by $900(m-1)$ and apply Markov's inequality to each sign at parameter $(h-30)/(900(m-1))$.

For a randomized procedure making $B$ queries, fix its coins and take the path of completely positive replies. A union bound multiplies the displayed probability by $B$. To identify the whole hidden vector add $`2^{1-m}`$ for the last guess. These bounds hold **even if queries switch back and forth between the markings**. Thus a fixed missing fraction costs exponentially many queries for locating the orientation or observing any failed count. A polynomial number can still miss every failure when $h$ grows faster than $`\sqrt{m\log m}`$. This restriction concerns what the oracle returns. In particular, it gives no lower bound on deciding the mark from the initially granted field constants or acquiring the signs from all original data.

## Full support gives the answer

On a full signed direction constant within every group, compare the proposed phases to the hidden ones after aligning the root. Let $j$ count the mismatched ordinary groups, so $b=30j$ sites disagree. The exact range of the measured total $Y$ is

```math
       d\le Y\le n-d,\qquad d=\max(0,k-b,b-k-13).
```

Every integral value in it is attainable. To minimize, first put positives on the $b$ sites where the proposed and true orientations differ. When $`b\lt k`$ fill the deficit elsewhere. When $`b>k+13`$ use only $k+13$ of them. Complement to maximize. A path of individual flips between the two endpoint assignments exists in the allowed band. While unequal sites remain, move toward the target in either direction that stays in the band. At an endpoint of the band at least one such move exists, by feasibility of the target. The measured count changes by one per flip.

The same range holds for integer acceptance of the rounded screen. The full-site column bounds put the true sum in $`[k-e,k+13+e]`$, where $`e=3L\gamma`$. Complementing $b$ terms can lower that sum by at most $`b+4b\gamma`$ because a site marginal lies between $`-\gamma`$ and $`1+2\gamma`$. Use also the opposite orientation and the per-site bounds. Since $`e+4n\gamma<1`$, this proves the exact integer limits. In particular even the smallest mismatch at three groups is covered.

The wrong trial always gives modular residue fourteen. The [original ascending test](../experiments/shared_integer_from_numbered_cubic_tables.py) records the first hit among $`14,29,\ldots,30m-1`$, starting at index zero. Record $m$ on exclusion. The index equals $`\lfloor d/15\rfloor`$ in both cases. For $j=0$ the first value at least $d=k$ lies above $k+13$. For $`j>0`$ we have $`d\le k-17`$, so the next candidate fits. Thus

```math
      I(m,j)=
      \begin{cases}
        m-2j & 2j\le m,\\[0pt]
        2j-m-1 & 2j>m.
      \end{cases}
```

It is injective in $j$ because the two pieces have opposite parity and each is strictly monotone. The [full comparison](../experiments/first_gram_prefix_for_paired_demand_rows.py) at `9d04a65e` tries each mark, forms groups of equal or opposite nonzero field columns and starts at any orientation consistent with them. Verify a proposed full direction at both primes before each query. At the wrong mark, toggling one ordinary group changes $j$ by one, revealing whether it needs reversing. Thus one baseline, $m-1$ toggles and one final check suffice. On an honest trial an exclusion is impossible. The inferred graph or phases never certify exclusion by themselves. This is a polynomial alternative to the two-hit reconstruction, with more expensive real tests. It separately accounts for the full-support comparison left open by a two-group experiment.


## Checks on the original inputs

At `6f84cca5` the [fresh checker](../experiments/check_the_conflicts_of_paired_demand_rows.py) prints actual signed clauses, completes an assignment by the two matching searches and scores the entire resulting word. Swapping the destinations of two negative tokens can violate exactly one new cross-row clause, without changing a site sign or any old charge solution.

| Groups | Variables | Clauses | New exclusions | Zero-based sole failure |
|---|---:|---:|---:|---:|
| 3 | 30,284 | 347,225 | 4,545 | 147773 |
| 4 | 47,144 | 677,471 | 7,860 | 217142 |
| 5 | 67,684 | 1,182,845 | 12,075 | 288486 |

The [same-site control](../experiments/check_one_extra_site_after_a_paired_token_collision.py) weakens a different clause. The previous thirteen free bits give 2,730 and 1,430 possibilities separately and none jointly at the wrong mark. Fourteen give 5,461 and 3,004 with one common choice. On the three-group source let just two negative tokens share a site. This raises the possible positive count from 58 to 59. Use 29 positives at the root and fifteen in each ordinary pool. Both tori now balance in every pool at the wrong mark. On **each** fixed sign the word loses just the same zero-based clause 206073. Its removal leaves the honest and wrong words satisfying all 347,224 remaining clauses, so the forced-mark promise has been lost. The extra cross-row clauses all remain present.

The three-group test uses 2,491,143 shuffled labels and 3,389,790 sparse untyped pair observations. Every one of the 103 site classes was found, including 101 representatives from clause records. The first three labels were 341, 425, 1062. For each mark, on 354,312 table scopes the previous two row proposal routines both declined on the same 18,283 active labels. The intersections found all ninety actual rows, each of length 101. Both marker trials gave identical signs with 61 reversals. The [bounded sum test](../experiments/one_residue_direction_from_disconnected_groups_of_sites.py) kept only 45 at the honest mark and eliminated all six wrong-mark candidates. The original written entrance passed the eight miniature controls at its earlier binary stage.

Use the same cumulative checkout `6f84cca5` for the [comparison checker](../experiments/check_gram_prefixes_when_the_rows_are_paired.py), which imports that printer. It extended 225 actual endpoint and intermediate patterns at 73 sites in the four-group source. At 3, 4, 7 and 8 groups it separately computed the attainable integers by varying the two parts of the site assignment and used them to supply the earlier loop's log. At eight groups all 128 hidden orientations passed with at most nine full tests. The indices in increasing order of mismatch were 8, 6, 4, 2, 0, 1, 3, 5. Injectivity was also checked numerically through 256 groups. The large calculations use sparse numbered projections or the exact count ranges. They do not instantiate the full growing scalar matrix or solve its dense Gram system.

[PairedDemandQueries.lean](../lean/PairedDemandQueries.lean) at `bec70a4c` checks the three neighborhood claims from the graph hypothesis without axioms. It also checks the first-index formula from the floor and its injectivity using only `propext` and `Quot.sound`. Lean 4.19 ran with `--trust=0 -DwarningAsError=true`. The printed acquisition, matching support, moment and probability arguments remain mathematical proofs.

The distinction here is between sparse recovery from untyped conflicts and the reach of limited-support scalar observations. Full-support real tests succeed on the same inputs. Neither method supplies an unrestricted algorithm for the conditional objective.
