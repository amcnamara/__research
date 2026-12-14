# Reading the SAT marker on disjoint triangles of paired prism contacts

December 13 UTC. Family 947. [Cycle system](../experiments/permuted_singletons_on_cycles_of_paired_prism_contacts.py) · [Path construction](../experiments/satisfying_paths_in_triangles_of_paired_prism_contacts.py) · [Independent counter](../experiments/reading_triangle_choices_at_a_numbered_prism_marker.py) · [Lean](../lean/ActivatedPrismPath.lean)

## Decision

Require the [one-shore measured prism](fixed-pairs-on-one-shore-of-the-measured-prism.md) to have exactly two paired contacts and one incoming singleton at **every** right cell. This admits the empty matching as a public default. Even requiring every component of the paired graph to be a triangle, the activated marker can have exact floor odds
```math
  1 : 2^{p+2n+15m}\#\mathrm{SAT}(F)
```
for any three-literal CNF on $`n\ge1`$ variables and $m$ clauses, with $`p\ge1`$ freely chosen. Repeated literals are allowed. The actual contact graph is simple, bipartite, cubic and connected. The paired graph, tags and default are fixed at common $(n,m,p)$. All dependence on the literals is in a permutation of the singleton contacts.

For any fixed total variation tolerance strictly between zero and $1/2$, a uniform polynomial-time quantum sampler of the two untouched names for this promise is equivalent to $`\mathrm{NP}\subseteq\mathrm{BQP}`$. The XOR alone suffices. Under the external premise $`\mathrm P=\mathrm{BQP}`$ this is equivalent to $`\mathrm P=\mathrm{NP}`$. No such general sampler has been constructed here.

## Exact model after the signed read

Grant the [signed unordered receiver](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) with its supplied frame, the [rotation rule](rotation-covers-for-prism-matchings-with-reciprocal-color-exchanges.md) and [matching weight](fixed-pairs-on-one-shore-of-the-measured-prism.md#what-remains-after-selecting-a-matching). The receiver gives labelled triples, an edge index, an inversion bit and a common physical lift count. The cycle code takes the first two of these and works at the labelled level. Preserve the inversion for the final marker. The transformation describes inputs to the measured service problem. It uses a separate encoder from the [original guarded double split](reading-the-guarded-sat-marker-after-both-prism-splits.md).

Write $`x_i=1`$ when left cell $i$ uses both of its tied contacts. Every left cell is distinguished, even when the two neighbors might be shared. At right vertex $j$ let $`u_j,v_j`$ be the two tied neighbors and $`\sigma^{-1}(j)`$ the source of its incoming singleton. The singleton map $`\sigma`$ is bijective. Feasibility is exactly
```math
 x_{u_j}+x_{v_j}\le1,\qquad
 x_{\sigma^{-1}(j)}\le x_{u_j}+x_{v_j}
 \qquad\text{for every } j .
```
Indeed an uncovered vertex needs its unique singleton, so any selected pair must have its own singleton target covered by a pair. On an unselected cell the singleton is active precisely if the target is uncovered. Otherwise that cell uses the silent rotation. Thus the weight of every feasible matching is one. In particular all $`x_i=0`$ determines one solution, including every contact and rotation.

**First test.** Index one length-$`d`$ cycle by the vertices $j$ between flags $j-1,j$, modulo $d$. Put $`\sigma(i)=i+2`$. An active $i$ forbids $i+1$ and forces $i+2$. On odd cycles only the default survives. On even cycles there are also the two alternating perfect matchings. Directly enumerating all three rotations of every left cell gave exactly this for lengths three through nine. An empty matching is always allowed, so the [previous forced bridge](fixed-pairs-on-one-shore-of-the-measured-prism.md#a-twelvefold-zero-and-equality) has lost its premise.

**Triangle convention.** Within each triple of flags, name a right vertex by its opposite flag. Then $`u_j,v_j`$ are the two other flags in that triple. Each triangle can be empty or select one flag. An active $i$ must see a flag other than $`\sigma(i)`$ selected in the target triangle. Targets in the same triangle are legal only at $`\sigma(i)=i`$, since all three physical contacts of a left cell must go to distinct right cells. Such an $i$ is necessarily inactive. These local contacts are legal and are used below. Equivalently each triangle is a vertex of a directed graph with three incoming and three outgoing arcs. Choose at most one outgoing arc. An incoming choice needs an outgoing one and forbids its own designated output. The selected part may include extra paths ending at a cycle. Counting cycles alone could miss these paths.

## Placing choices and pricing the spare targets

Take real flags with disjoint forbidden pairs. Give each flag a successor set of size one or two. If selected, the flag must have exactly one selected successor. A two-element successor set must be one of the forbidden pairs. In the construction below, a flag receiving two individual demands is unpaired. Each paired flag receives at most one individual demand. A pair receives at most one joint demand. No flag points into its own group.

1. Put one forbidden pair or one lone flag in each core triangle. Fill the other positions with dummies. A joint request uses the target opposite the dummy. An individual request for a member of a pair uses the target opposite its partner. For a lone flag, two distinct targets can each request it individually by covering it together with one dummy.
2. If there are $D$ dummies, there are exactly $D$ unused targets, since each real flag has one request and each core triangle has three target slots. Pair them off with the dummies in any fixed order. For each dummy $d$ and unused target $k$, introduce an auxiliary triangle $(a,b,c)$ and set
```math
 \sigma(d)=a,\qquad \sigma(b)=b,\qquad \sigma(c)=c,\qquad \sigma(a)=k.
```
3. Both $b,c$ are impossible, so $d$ is also impossible. The remaining flag $a$ is optional if target $k$ is covered in the core and is off otherwise. This proves that the real choices have precisely the requested constraints. All singleton targets have been used once. The actual contact graph has no loops or multiple contacts, including at the self-opposite flags $b,c$.

For any legal real set of size $s$, exactly $2s$ core targets are covered. Let $h$ of those be reserved by requests from real flags, **whether or not those predecessors are selected**. The exact number of full matchings is $`2^{2s-h}`$. Each leftover covered target contributes one independent optional bit. This is multiplicity of distinct matchings, with no further multiplier per matching. In particular the all-off real choice has only its empty completion.

The direct three-way implication cycle with each real flag in a separate triangle gives $000$ once and $111$ eight times. A raw equality assumed to have equal counts would change the odds. The activation price will instead be computed for a full path.

## One real path per assignment

The path avoiding forbidden pairs construction in [Kováč, Theorem 1 and Figure 2](https://arxiv.org/pdf/1111.3996#page=4) makes a variable choice and then a choice of a true literal per clause. Use that existence argument as a starting point. A clause with two true literals can have two choices there, and a variable can have several forbidden partners. We also need to exclude active suffixes with no selected predecessor. The [registered seeded NAE test](choosing-nae-flip-components.md) asks for a partner of equal value even at an unselected head. Here an inactive head imposes no demand and the target flags always exclude each other.

**One fork.** From a previous flag request one of two new entrance flags. Follow a directed chain on each arm to its own exit. Forbid the two entrances together and also forbid the two exits together. Both exits point to a common new merge flag. All chain links are individual requests. Given an active predecessor, exactly one entrance is selected. Its arm forces the corresponding exit, so the other exit is off. Every flag in the rejected arm would eventually force that exit. Thus the entire rejected arm is off. The same argument works for an arm containing nested forks, by induction on nesting. Every active flag inside such an arm has a directed continuation to its exit.

Make a ring of $p$ lone padding flags, followed by one fork per variable, then a balanced binary choice of four arms per clause. The last merge returns to the first padding flag. Every nonempty real selection has an infinite directed continuation. Deleting the return arc leaves a DAG, so any such continuation must pass the first padding flag. From that flag the fork argument fixes every active and inactive branch. This proves an exact path property even though a predecessor is not required locally. With one free binary choice and one padding flag the counts are $`1:16`$. Removing the exit exclusion while retaining the entrance exclusion changes them to $`1:48`$. Identifying the padding flag with the merge in the intact example gives $`1:8`$.

**Clauses.** The four leaves for literals $a,b,c$ have the following lists of required truths, with the last leaf deliberately impossible.
```math
 (a),\qquad (\neg a,b),\qquad (\neg a,\neg b,c),\qquad (a,\neg a).
```
Pad each list to length three with unconstrained flags. For every actual test use a fresh flag on the tested arm. Insert one fresh position on both paths of its variable, and forbid the tested flag together with the position on the variable path that would falsify it. Every position has at most one forbidden partner, even with repeated literals. Thus only the first true literal can be chosen, and no leaf works if the clause is false. Each satisfying assignment gives exactly one nonempty real selection. Each unsatisfying assignment gives none.

The construction meets the placement restrictions. Entrance flags receive one joint request, and exits and test positions receive one individual request per position. Every merge receives two individual requests and has no forbidden partner. Padding positions each receive one. No demand is within a group because no path arc joins forbidden partners. The actual contact graph is connected. Each triangle induces a connected six-cycle of paired incidences, the real requests link all core groups through the paths, and every auxiliary triangle touches a core group. All three contacts at each cell are distinct.

**Exact charge.** A fork introduces five flags and two forbidden pairs outside the two interiors. A four-way choice uses three forks. The eight tests per clause add 16 variable positions and 12 clause positions including the padding. The total number of real flags is $p+5n+43m$ and there are $2n+14m$ forbidden pairs. Thus there are $p+3n+29m$ core triangles and $2p+4n+44m$ dummies. With the auxiliary triangles the total is
```math
 t=3p+7n+73m .
```
On an active route a variable contributes three flags plus one position per test of that variable, totaling $3n+8m$. Each clause activates two forks along its chosen branch, including their two merges, plus three positions. Hence $s=p+3n+17m$. Each active entrance covers one joint request slot. Each ordinary active flag covers one individual request slot. Each active merge covers two because it has two predecessors, even though exactly one is selected. No other real request target is covered, since the targets contain exactly their requested real flags plus possible dummies. Consequently
```math
 h=s+n+2m,\qquad 2s-h=p+2n+15m .
```
This power counts the independent optional predecessors per satisfying assignment. When no real flag is active all auxiliary flags must stay off, so the default is unique. A uniform proposal on the four matchings of each triangle survives with probability
```math
 \frac{1+2^{p+2n+15m}\#\mathrm{SAT}(F)}{4^t}
 \ \le\ 2^{1-5p-11n-131m}.
```
The last bound uses at most $2^n$ assignments. It prices that proposal only.

The [Lean check](../lean/ActivatedPrismPath.lean) proves the blocked flag and dummy rules, the equal entrance and exit bits, first-true uniqueness and the arithmetic of $2s-h$ from the displayed slot counts. Lean 4.19 at trust zero reports no axioms for `firstTrue`, and at most `propext`, `Classical.choice` and `Quot.sound` for the others. The path concatenation, slot counts and complexity transfer above are mathematical arguments.

## From a flag to the two physical names

Place the first padding flag last in the first core triangle, so it is numbered 2 and the other two flags are dead dummies. Right vertex zero is between flags 2 and 1. Give the singleton rotation index zero and the tied contacts of 2 and 1 rotation indices one and two. Thus selecting rotation one reads the active flag directly. Complementing rotation zero gives the same result. Use the singleton rotation as the default at every cell, keep the numerical color addresses in sorted order, and apply the [three-class split](linear-three-use-prism-services-with-a-fixed-default-and-two-unmeasured-names.md) with the marker at the second or inverted first position. The split is parsimonious. There are $B=6t$ cells, $9B$ labels and $V=81B$ split variables.

With $U$ spare old edges put $N=38(3+3V+U)/3$ and $L=2+4V$. The exact floor counts in XOR order are
```math
  2^V3^{U+3}\,2^{29(N-L)-14}
  \left(1,\;2^{p+2n+15m}\#\mathrm{SAT}(F)\right).
```
The two factors count logical spins and named exteriors, respectively. Both names together can be complemented without changing the logical spin. Thus each name alone is fair even conditional on the marker. At common size the frame, signed file and empty default can be the same. The comparison outcomes for whole bundles are placed in the first lane with the appropriate gauge sign, so concentrating the required parity in that lane supplies a common named default.

The [receiver's thermal bound](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) is at most $`2^N(524643/134217728)^{2N+31}`$. Given a sampler with TV error $`1/2-\epsilon`$, choose $p$ with $`2^{-p}<\epsilon/4`$ and enlarge it if necessary so the thermal bound is also below $`\epsilon/4`$. The reported XOR-one probability is above $`1/2+\epsilon/2`$ for satisfiable formulas and below $`1/2-\epsilon/2`$ otherwise. Repetition decides 3-SAT. The file with $N(7(2N+31)/2+3)$ pivots, the supplied frame and all measured pairs have polynomial length. This argument requires neither a hidden assignment nor preparation of an unknown frame.

Conversely grant the [earlier weighted prefix argument](exact-cover-in-the-measured-ordinary-word-of-a-homogeneous-planar-sat-prism.md) using [Stockmeyer's randomized approximate count](https://doi.org/10.1137/0214060). A compatible exterior with $v$ failures among $P$ parity factors receives $`524643^v 134217728^{P-v}`$ binary auxiliary indices, by testing an integer against that bound. The test and its bit lengths are polynomial on the explicit input. Use NP emptiness and relative count estimates for the two XOR sectors of these extended words. Normalize and add an independent fair first name. If both nonzero counts have relative error at most $`\rho<1`$, the resulting TV error before rounding is at most $`2\rho/(1-\rho)`$. Charge failures and finite coin precision to the remaining budget. Assuming $`\mathrm{NP}\subseteq\mathrm{BQP}`$, amplify all simulated NP queries so their combined error fits that budget. This gives any fixed positive tolerance. At tolerance $1/2$ the independent fair pair suffices without an assumption.

## Independent sector counts

[Exhaustive cycle tests](../experiments/check_rotation_prices_on_cycles_and_permuted_triangles.py) checked both left and right marks and all three rotation types. [Path tests](../experiments/check_first_true_paths_on_numbered_prism_triangles.py) compared independently enumerated satisfying inputs with the [received counter](../experiments/reading_triangle_choices_at_a_numbered_prism_marker.py). The latter takes only the shuffled labelled triples and the marker. It recovers the flags, writes one binary exclusion and one ternary implication per target, then eliminates flags conflicting with both successors. It branches on the residual clauses after unit propagation, accounting for every unused bit in a completed branch. Disjoint terminal subcubes permit exact unranking. An exceeded call budget returns no count. There is no polynomial bound for general inputs.

| Triangles | Variables, clauses, padding | Marked count | Branch calls per sign |
|---:|---|---:|---:|
| 10 | 1, 0, 1 | 16 | 4 |
| 83 | 1, 1, 1 | 262144 | 4 |
| 156 | 1, 2, 1 | 0 or 8589934592 | 4 |
| 97 | 3, 1, 1, all eight polarities | 29360128 | 30 |
| 170 | 3, 2, 1 | 962072674304 | 32 |
| 169 | 2, 2, 3 | 137438953472 | 10 |
| 332 | 4, 4, 4 | 47223664828696452136960 | 158 |

Each unmarked count is one. The same-size pair of 156 triangles uses a threefold repeated positive literal in the first clause, with the same or the negated clause second. Both assignments went through the full three-class program whenever legal. Removing the blocked-flag deduction increased four calls to 156 at ten triangles and exceeded the 2,000-call cap at 83. The older [three-address join](../experiments/check_all_three_addresses_on_the_fixed_pair_prism_guard.py) returned both sectors and physical label selections at ten triangles with peak boundary 11. Its same 12-million candidate product cap stopped at 33,831,616 for 83 triangles and at 13,104,000 or 16,961,280 for the two 156-triangle instances. This measures the given merge order and budget. These larger tests use labelled inputs, with the three-class service word checked through 156 triangles on the one-variable rows.

## One transposition on a common print

Number three triangles consecutively starting at zero. These two singleton permutations differ on flags 2 and 5 alone.
```math
 \begin{aligned}
  &(3,4,5,1,0,6,2,7,8),\\[0pt]
  &(3,4,6,1,0,5,2,7,8).
 \end{aligned}
```
Direct rotation enumeration gives the empty matching and sets $`\{2,3\},\{2,4\}`$ for the first, and just the empty one for the second. Flag 1 is impossible in each, so the right vertex zero readout just described applies. The independent full join, matching formula and direct enumeration agree on $`1:2`$ versus $`1:0`$. These are smaller controls of the restriction, separate from the formula compiler.

All exchanged singleton contacts are active at the common default. Four labels change their color incidence. With numerical addresses kept fixed, eight service successors change. First-appearance order would have moved other slots and given twelve changed successors. Using the fixed order, 240 of 175034 measured pairs change, with 4993200 pinned names and $N=55480$. The logical and physical multipliers are $`2^{1458}3^6`$ and $`2^{1439720}`$.

The [signed stream test](../experiments/check_both_prism_names_on_three_triangles_of_paired_contacts.py) takes the same representative word indices in both formats. It checks the taps, every measured comparison, a single common exterior default across both signs and both lists, and then seven entire assignments against each one-repeat stream. Here are their literal losses. Each sign lists the random and aligned lifts of one marked selection and a random lift of the other.

| Layout | Clauses | Default | Direct | Inverted |
|---|---:|---:|---|---|
| Bare | 205553400 | 561139 | 1018310, 520936, 1017160 | 1018744, 520933, 1016959 |
| Decorated | 270465000 | 559121 | 1017527, 519037, 1016365 | 1016411, 519043, 1016349 |

The limit is $16227900/16$. At registered multiplicity the [same grouped repetition calculation](fixed-pairs-on-one-shore-of-the-measured-prism.md#direct-comparisons-and-verification-boundaries) gives the same pass pattern at $969857946900/16$. For example the bare direct scores become $60828088900,5624051266,60700449250$. Only the default and aligned lifts pass. This is a separate verifier calculation on supplied selections. The construction of a general sampler remains open.

Run the three linked Python tests with Python 3, NumPy and NetworkX. The last requires separate runs with arguments `0` and `1`. Its hashes cover the one-repeat rows and every assigned bit.
