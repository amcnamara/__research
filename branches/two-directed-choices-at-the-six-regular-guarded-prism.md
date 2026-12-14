# Two directed choices at a six-regular guarded prism

[Unpadded amplification](a-single-viable-pair-in-an-unpadded-six-use-prism-guard.md) requires no extra SAT variables. Every viable core of the signed serial construction has a linear number of independent changes. The fixed-core count also gives exact two-name sampling when the remaining core pieces are small.

[A single missing clause](one-clause-below-the-saturated-guarded-prism.md) leaves exactly one single change in both control families. Charging the last two chain sites protects the one-eighth comparison with three primary names of degree five and all others of degree six.

December 13 UTC. Family 947. [Constructor](../experiments/two_directed_choices_at_a_six_regular_mixed_prism_guard.py) · [Clause tests](../experiments/check_the_two_paths_in_a_six_regular_prism_guard.py) · [Two measured names](../experiments/packed_names_for_both_paths_on_the_six_regular_guard.py) · [Lean](../lean/SixRegularPrism.lean)

**Decision.** Existence of a nonconstant satisfying assignment is NP-complete for connected mixed ternary CNFs with distinct unsigned scopes and exactly six uses per variable. Both constant words satisfy, and changing just one bit of either word always fails exactly one clause. For the two requested physical names on the original signed guard with these restrictions, a uniform quantum polynomial-time sampler with joint total variation at most $1/6$ minus a positive inverse polynomial in the printed size exists if and only if SAT is in BQP. The same holds on the larger class of proper mixed guards of maximum degree six. The degrees count primary clauses, before the two splits.

The [constant-word reader](the-guarded-prism-when-both-constant-words-satisfy.md) already gives error strictly below $1/6$ on each finite input. Its slack can vanish exponentially. It gives arbitrary inverse-polynomial accuracy classically at maximum degree five, or at average degree bounded below six by any fixed positive amount. This settles the missing degree between five and seven for the stated comparison. Under the external premise $P=BQP$, the improvement at degree six would imply $P=NP$. Constructing such a sampler remains open.

## The two paths

Grant the unrestricted nonconstant satisfiability theorem of [Creignou and Hébrard, Proposition 4.7](https://www.numdam.org/article/ITA_1997__31_6_499_0.pdf#page=8), with [these two mixed relations](the-guarded-prism-when-both-constant-words-satisfy.md#amplify-only-the-nonconstant-sector). Its statement does not give the six incidences or the number of extra assignments. The earlier seven-use transfer spends six occurrences on equality and a seventh on the clause. The construction below puts the choice in the two triples that block the individual changes.

For a site $u$, a bit $b$ and two distinct successors $v,w$ different from $u$, write $`H_b(u;v,w)`$ for the requirement that $u=b$ forces at least one successor to equal $b$. Its actual signed clause is
```math
 H_1=(\neg u\lor v\lor w),\qquad H_0=(u\lor\neg v\lor\neg w).
```
Call the first direction red and the second blue. Each site has one head of each color. Each head forbids exactly the change at its site about the constant $1-b$. This is forced in any instance with only two solutions at maximum degree six and at least three variables. Each proper mixed triple blocks just one of the $2n$ single changes, and the incidence bound allows at most $2n$ triples. Thus the whole degree budget must be spent, with each change blocked once. It remains to arrange four successor occurrences per site.

Start with a SAT instance $F$ on a nonempty list of variables and a nonempty list of clauses of widths one to three. Repetitions of a literal use separate positions. Give the variable list $h$ additional unused bits. We first prescribe two directed acyclic graphs. Each has one entrance, one final outgoing arc to a destination still to be supplied, and one or two outgoing arcs per vertex. The only common vertices are individual literal positions, one per occurrence.

* Red traverses the clauses in series, with a private start and end per clause. For width one or two the start leads to the positions and those lead to the end. For width three the start leads to the first position or a private split. The split leads to either of the last two positions. They lead to a common private merge and then to the end, while the first position leads directly to the end.
* Blue traverses the variables in series. At each private start it selects a positive or negative arm, each beginning at its own private vertex. The arm visits **all** occurrences of that sign in order and then the private end. An empty arm goes from its private vertex straight to the end. This includes both arms of each additional variable.

Connect each end to the following start in its own graph. Prepend private chain vertices to the shorter graph until each color has $a$ private vertices. Write $V$ for their union with the common positions, $`p=|V|`$. Each graph has $p-a$ sites. Indegree is at most two even with the incoming arc at the entrance. Forks are private.

Suppose the red entrance is one, the blue entrance zero, and each activated graph vertex has a successor of its color on a prescribed arc. Then there is a red path of ones and a blue path of zeros from the respective entrances to the exits. They cannot use the same occurrence. Set a variable false if its positive arm starts at zero, true otherwise. In the second case the negative arm must start at zero. In the first case the positive chain must carry zeros even when both arms start at zero, since its internal successors are forced. Thus every false literal has value zero at its position. Red sees a one in every clause, so this assignment satisfies $F$. This implication uses forced steps out of all activated vertices, including an arm outside the particular path chosen.

Conversely, write each literal truth at its own position. Put one at private red vertices except that a split gets the OR of its two following positions. Put zero at private blue vertices except that the positive and negative arm starts get the variable and its complement. This provides a continuing one at each activated red vertex and a continuing zero at each activated blue vertex, provided the two exits reach one and zero respectively. The arm starts record the complete assignment, including the $h$ extra choices.

## Ten clauses force the entrances

Use names $A,B,X,Y,Z,C,D$, numbered $`0,\ldots,6`$ internally. The following table gives both pairs of successors at the first five heads. $C,D$ will be the first two rail sites.

| Head | Blue | Red |
|---|---|---|
| $A$ | $B,Z$ | $Y,Z$ |
| $B$ | $X,Y$ | $X,Z$ |
| $X$ | $C,D$ | $A,Y$ |
| $Y$ | $Z,D$ | $X,C$ |
| $Z$ | $X,Y$ | $C,D$ |

The table can be checked by trying $2^7$ words. The strings $ABCD=0000,0001,1101,1111$ each have one extension, and $0010,1010,1110$ each have four. There are no others. In particular $AB=01$ is impossible, $AB=10$ forces $CD=10$, and equal $C,D$ force all seven sites equal. For $ABCD=1010$, the four choices of $XYZ$ are $001,010,011,101$. Each of $X,Y,Z$ receives four successor occurrences, $C,D$ receive three each and $A,B$ one each. The search for this finite table imposed the ten different scopes and these capacities directly. The proof uses just its displayed rows.

### Fill the four successor occurrences

Let $K=p+3$, $t=K-1+a$. Use paired rails $`r_i,s_i`$ for $`0\le i\lt K`$, starting at $`r_0=C,s_0=D`$, and disjoint pools $P,Q$ each indexed from zero to $t-1$. There are
```math
 n=5+2K+p+2t=15+5p+2a
```
sites. Here are all the remaining red heads. For blue interchange $r,s$, interchange $P,Q$, interchange $A,B$, and use the blue graph in place of red.

1. At $`r_i`$ use $`s_i`$ and $`r_{i+1}`$, taking the red entrance as the latter at the last step.
2. At every red graph vertex use its prescribed successors, sending the final outgoing arc to $`Q_0`$. When there is just one successor, fill the other slot with a fresh member of $`s_1,\ldots,s_{K-1}`$. There are enough since at most $p$ are needed.
3. At $`Q_i`$ use $`Q_{i+1},Q_{i+2}`$ when available. At the penultimate site use $`Q_{t-1},A`$, and at the last use $A,B$.
4. At all $K$ sites of $s$ and the $a$ blue-only vertices use pairs from the list consisting of two copies of $Q$ and one extra copy each of $`Q_0,Q_1`$. Its length is $2t+2=2(K+a)$. This finishes four arrivals per $Q$ site, including one exit at $`Q_0`$ and one arriving chain edge at $`Q_1`$.
5. Each $P$ site supplies two arrivals to $V$ or $`s_1,\ldots,s_{K-1}`$. Give each site in these target sets exactly two arrivals in steps 1, 2 and 5 combined. If step 2 used $b$ single continuations, the graph has $2(p-a)-b$ arrivals in $V$ including the entrance and subtracting the exit. The deficit on $V$ is $2a+b$, with every individual deficit nonnegative. The other rail needs $2(K-1)-b$ arrivals beyond its paired and predecessor usages. The total is $2t$.

In both list fillings sort by site, split in half and pair corresponding positions. Every multiplicity is at most three and at most half the list, so the two successors differ. Neither can equal the head. The two constructions together supply four arrivals at every graph vertex, at every later rail site including its paired and predecessor arrivals, and at each pool site. Each initial rail has three internal arrivals and one from its partner. Each of $A,B$ gains three from the two chain ends. With the two heads this gives six uses everywhere.

### Distinct scopes and both directions

Each of the ten initial scopes contains a private site among $X,Y,Z$, used nowhere else. They are pairwise different. The remaining scopes can be checked without relying on literal signs.

* A scope of rails alone contains a unique matched pair and the next member of just one rail. The last pair instead leads to one of two different private entrances.
* A scope in $V$ alone contains its private fork. In a given color no two forks have the same triple since that would give a directed cycle. A single continuation uses a distinct opposite-rail blocker, and its exit uses one pool site as well. The two colors use disjoint blocker sets.
* Chain triples have three consecutive pool sites, the final two with a terminal, or the last one with both terminals. An inactive head has two sites in a single pool and one in the opposite rail or in $V$. Its head is determined, and these two-pool-site rows use different pools in the two colors.
* A source head in $P$ has one pool site and two sites in $`V\cup s`$, using $s$ here for the rail set. The only exit with a site of $P$ has a site of $r$. Source heads in $Q$ obey the interchanged rule. Within either pool the unique pool site identifies the head.

For red on all external sites, including $C,D$, take the order $P$, the increasing $r$ rail, $V$ in red topological order with unused vertices last, $s$, the increasing $Q$ chain, and finally $A,B$. All red arrows other than the original lock rows go strictly forward. Blue has its own interchanged order. Every external vertex therefore connects to $A$ or $B$, giving connected incidence. Moreover, any external one leads by red steps of ones to a terminal one. Any external zero leads by blue steps of zeros to a terminal zero.

Equal $A,B$ now force the entire external assignment constant, hence $C=D$ and all three private sites have the same value. In a nonconstant word the table forces $AB=CD=10$. From $`r_i s_i=10`$ the two rail heads force the next pair to be $10$, including the entrances. The single continuations have their alternative blocked. Consequently a red one and a blue zero reach the two exits and the argument above decodes a satisfying assignment. The values in the two pools can never create a bypass.

In the reverse direction set every $`r_i s_i=10`$, all of $P$ to zero and all of $Q$ to one. The red chain leads to $A=1$ and the blue chain to $B=0$. Source heads do not activate. Inactive graph and rail heads of the opposite color have the required pool successors. Use the assignment construction in $V$ and any of the four lock fillings. Distinct values of the original and extra bits are visible at the arm starts.

All steps are polynomial, with a linear number of emitted sites in the source list length plus $h$. Writing $W$ for the number of words satisfying the output,
```math
 \#\mathrm{SAT}(F)=0\ \Longrightarrow\ W=2,\qquad
 \#\mathrm{SAT}(F)>0\ \Longrightarrow\ W\ge 2+4\cdot 2^h\#\mathrm{SAT}(F).
```
The inequality allows other choices of internal positions. This proves hardness, and a nonconstant word is an ordinary NP certificate.

## Transfer to the signed pair

Apply the [same guarded compiler and both splits](reading-the-guarded-sat-marker-after-both-prism-splits.md), with zero unconditional padding. The new free choices belong inside the two paths, so neither constant has extra extensions. The sampler gets numbered signed clauses, the calibrated frame, the unordered measured comparisons and their results, and the two addresses. No path labels, terminal names or old words are supplied. The [signed inverse](recovering-the-signed-cnf-of-a-guarded-prism-from-its-numbered-rows.md) permits the comparison algorithms to operate directly on these inputs.

Use [the original common multiplicities](reading-the-guarded-sat-marker-after-both-prism-splits.md#draw-the-pair-before-knowing-the-count). For $m$ final blocks, $`V_0=9m`$ service variables, $U$ spare edges, $N$ logical spins and $`T=4V_0+2`$ complete links, each accepting word and the **one separate default** have
```math
 D_0=2^{V_0}3^{3+U}\quad\text{logical choices},\qquad
 L=2^{29(N-T)-14}\quad\text{named lifts per logical choice}.
```
The marked edge has membership equal to acceptance XOR the inversion bit. The physical offset cancels that bit. The first requested name is fair conditional on XOR. Put $R=2N+31$, $q=(524643/134217728)^R$. After cancelling the common factor $L$ and the floor weight, the true XOR-one probability satisfies
```math
 p_1=\frac{D_0W+h_1}{D_0(1+W)+h_0+h_1},\qquad
 0\le h_0+h_1\le 2^{N-T}q,\qquad
 \left|p_1-\frac{W}{1+W}\right|<2^{-13N-217}.
```
Here the $`h_j`$ are the nonnegative logical weights above the floor at XOR $j$. The last inequality uses $`q<2^{-7R}`$. The first name may be drawn independently and the second completed from the XOR. Conversely projecting any proposed joint draw to XOR cannot increase its total variation error.

For an improvement $`\varepsilon(S)>0`$ bounded below by an inverse polynomial in total printed length $S$, take $h$ at least the original SAT length, growing linearly. The complete print including repetitions has polynomial length. For large inputs the heat error and $`2^{-h}`$ are each less than $`\varepsilon(S)/4`$. The sampled XOR mean is at most $`5/6-\varepsilon(S)/2`$ on NO and at least $`5/6+\varepsilon(S)/2`$ on YES. Use $`O(\varepsilon(S)^{-2})`$ independent calls to decide by the mean, handling finitely many smaller cases directly. For the converse, [bounded listing by SAT prefix queries](the-guarded-prism-when-both-constant-words-satisfy.md#the-separating-precision) gives any inverse-polynomial accuracy if SAT is in BQP. This proof concerns the two-name marginal.

## Finite controls and scope

[The clause checker](../experiments/check_the_two_paths_in_a_six_regular_prism_guard.py) starts with the ten rows and a ten-site activation test. The latter gives six versus two words but uses one site nine times. The regular tests reconstruct the heads from signs, check connectedness and both acyclic orders outside the lock, and use Z3 with all emitted bits free to seek a nonconstant word having a wrong terminal or rail, two positive-valued arm starts for one variable, or a failed decoded clause. All 68 tests passed, including 23 unsatisfiable sources. There were 41,016 emitted rows, 78 to 524 sites per instance, and 1,232 distinct constructed words summed across cases. The eight successive prefixes of the three-bit forbidden cube gave $2+16j$ constructed words for $`j=7,\ldots,0`$.

**General serial compiler.** The two inputs $(x),(x)$ and $`(x),(\neg x)`$ use 73 sites and 146 clauses at $h=0$. At $h=0,2,5$ the positive controls return at least 6, 18 and 130 distinct words on 73, 169 and 313 sites. The conflicting controls have just two. On both signs at $h=0$, recovery after the two splits reproduced all signed clauses and the constructed words lifted to distinct covers alongside one default. The 24,309-label cases needed 74 pins against a budget of 15.

**Separate 49-site test.** In [one_variable](../experiments/packed_names_for_both_paths_on_the_six_regular_guard.py), take six graph positions numbered from zero. Red uses $`3\to5\to0\to1`$ and exits. Blue starts at 2 and ends at 4. In the compatible case it can go straight to 4 or via 0 and 1 in order. In the conflicting case it must take 0 or 1 before 4. Only the direct route avoids the two red positions. This uses the same lock and degree completion. Exhaustive blocking of all 49-bit solutions gives $W=98,2$ respectively. Every nonconstant word has $AB=10$. The old pin counts are 51 and 50 against 14. The single q-Horn chart, balanced component reader and late free-half test decline all eight signed service inputs across the 49- and 73-site cases. Both constants alone give the earlier uniform error bound. The finite floor probabilities $98/99$ and $2/3$ differ by $32/99$, so the sharp asymptotic result uses the growing amplification.

**Physical check.** The 49-site tests have 16,317 blocks, no spare edges, 5,580,452 spins, 167,413,560 free exterior names, 17,622,434 observed pairs and $`L=2^{144798088}`$. Use negative exterior gauges everywhere, with all fixed names at zero. Each bundle has even gauge parity. Give the first $N$ names to the first lanes of the pinned triangle centers, then number free bundles consecutively. This is an allowed [packed original calibration](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md#packed-original-rows-and-verifier-control). The taps are 14,395,381 and 14,395,382 on the ordinary rail, 14,393,371 and 14,393,372 on the inverted rail.

The [packed test](../experiments/packed_names_for_both_paths_on_the_six_regular_guard.py) starts at predecoded bundles. It takes one minimizing logical lift per cover, checks the three service choices and every link, then checks each actual 30-bit bundle parity and all fourteen comparisons on the probe. The membership counts in order zero, one are $(1,W)$ and $(W,1)$ on the two rails. The observed XOR counts are $(1,W)$ on both. All 204 representatives passed, including the four defaults.

For a deterministic verifier witness set all pivots true. Only the first lane can carry a sign exception in an exterior slot. Every first bank passes by its pivot. In the second bank both exterior literals are negative on distinct names and at most one high lane in the entire file is set. Every raw clause therefore passes. Both original private completions at anchor zero were checked on all seven satisfying truth triples. Repetition preserves zero loss on both layouts. This uses the repeated rows implicitly via their verified local templates. It does not test an expanded file of this size. The deterministic representatives have no distributional guarantee.

**Reproduction.** Run each Python checker linked above with the experiments directory on the search path, NetworkX, NumPy 2 and Z3. The [Lean file](../lean/SixRegularPrism.lean) uses Lean 4.19.0, mathlib c44e0c8e and trust zero. Its six declarations check the ten-clause table, four active extensions, descent to a terminal, orientation, forced rail propagation and the local literal implication. The axiom reports use at most propext, Classical.choice and Quot.sound. The rank hypotheses, degree completion, construction of the paths, complexity and physical estimates are justified above.
