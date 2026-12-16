# What two positive paths through one gate must decide

A gate on every positive path of **two** SAT permissions must itself pay almost three gates per free data position in its cone. A weaker condition works when one operand of an OR is shared and the other is private. This note gives the cost and its hypotheses. The complementary read below uses a third permission. The [subsequent ordered-cut test](what-two-ordered-cuts-in-a-shared-sat-circuit-must-read.md) reads the middle answer directly and shows the assumed absence of that third positive path is impossible. Thus the earlier conditional calculation at the all-one corner cannot by itself give a realizable example. No monotonicity of the intermediate gates in the permissions is assumed.

## A family of tests for subcircuits

There are $`n=8\binom v3`$ permission bits for proper signed three-literal clauses on $v$ variables. Requiring a clause means putting its bit at zero. Reserve $`10t+4`$ underlying variables, with $`t=\lfloor v^{4/9}\rfloor`$. The signed triples on the remaining variables are data. Freely choose $m$ of those data positions and permanently set every other data bit to one. All permissions touching the reserve remain available to program the computation. Write
```math
M=\binom t2,\qquad E=Mv^2=O(n^{26/27}).
```

Use binary AND and OR with free constants, both signs of the source bits, unrestricted depth and unrestricted reuse. A test uses a list of data labels. The labels are different positions, but their underlying triples can overlap. For a switch at $i$, allow an extra data bit fixed to zero, different from $i$. All remaining data except the switches and these optional zeros are one. We need just the following property of a single-output circuit. Auxiliary sources may be set separately for each test, independently of the free switches.

1. At any single switch, some auxiliary setting gives exactly the switch.
2. At any $M$ switches with pairwise disjoint **groups** of underlying variables, in any order, some setting gives six-colourability on $t$ vertices. The group of each switch includes the variables of its optional zero. Associate the switches with the $M$ pairs of vertices. The graph has precisely the edges whose switches are zero.

Fixing more data to one preserves this property on the remainder. We use the following estimate, including for a cone of a circuit that meets the tests but may be wrong on every other input.
```math
s\ge 3m-O(E).\qquad (1)
```

Here $s$ counts internal gates. The [two-probe calculation](two-unsatisfiable-inputs-supporting-every-gate-of-one-proof.md) gives the relevant counting argument. We give the test-only proof below with its slack, since an estimate requiring exact SAT on the whole cone would not suffice.

First check how the tests arise. The three pad variables can all be forced false by requiring seven of their eight signs. These pads let us pin a single variable by a ternary clause. A different clause on a data triple has a signed literal absent from the switch clause, even when the two underlying triples coincide. Set that literal true to satisfy the optional zero. On a common variable this makes the switch literal false. Thus one can force the switch clause false for the single test, or reduce it to one free literal $u$ for the graph.

For each vertex require at least one of six fresh colour bits. For the edge with switch literal $u$ require
```math
\neg u\lor\neg c_{a,j}\lor\neg c_{b,j}
```
for each colour $j$ at its ends $`a,b`$. Use the other permissions freely, requiring no further clauses. A colouring sets the literals $u$ to edge presence and chooses one bit at each vertex. Conversely adjacent lists of true colours are disjoint. Each clause used to program these conditions includes a reserve variable. A length-six disjunction takes three private auxiliary variables by the usual ternary chain. We will also use length seven, which takes four. Thus both tests fit.

## Loss of a sign

A list of local changes will always involve boundedly many data positions per change. Whenever we count its exceptions, each position will occur in boundedly many changes. For $`O(E)`$ we allow constants depending on these bounds. Each variable belongs to $`8\binom{v-1}2`$ positions. Consequently more than $`O(E)`$ changes contain $M$ groups with pairwise disjoint underlying variables, by greedy packing.

Suppose a change uses at most one extra zero and boundedly many ones and cuts every use of one sign of its switch. It may apply local identities which never add gates. Loss of the positive sign is impossible even once. All remaining uses can only decrease the output on raising that switch, contrary to test 1. Loss of the negative sign is possible only $`O(E)`$ times, whenever the changes on disjoint groups apply simultaneously. Otherwise test 2 on $M$ of them gives a monotone circuit on edge absences. Dualize by interchanging the gate operations, complementing constants and using edge presences. This accepts pure seven-cliques and rejects six-colourable graphs. The [fixed seven-clique estimate](two-unsatisfiable-inputs-supporting-every-gate-of-one-proof.md#the-fixed-seven-clique-estimate) excludes it. In that proof the two per-gate errors are $`O((\log t)^{12}/\binom t7)`$ and $`O((\log t)^{12} t^{-1000/65})`$. Their sums tend to zero for **any fixed multiple** of $`n=O(t^{27/4})`$ gates. We can always assume such a size bound when proving (1).

The simultaneity needed here is syntactic. Fixing a literal to a controlling value forces its gate regardless of its other input. We can replace that gate at all its uses. The other local identities below are absorptions. For example $`P=x_i\land A`$ at an OR with $`N=\neg x_i\lor B`$ can be replaced there by $A$. At an AND the operand $N$ can instead be replaced by $B$. The same holds when the other operand is just the complementary literal. These identities hold for arbitrary values of the bodies, including when the bodies depend on other switches. In each list below, choosing disjoint groups makes the sign occurrences used in the local identities disjoint. The remaining changes propagate constants from fixed literals. They can be performed before deleting unused gates. There is no recomputation of support on the changed circuit.

## An accounting lemma with slack

Suppose $g$ designated free bits have at most one use of each sign. Require that a positive use be at an AND and a negative one at an OR. A use means a literal in an input slot. Assume the tests above on these $g$ labels. We can replace the circuit by one no larger, computing the same function and satisfying the occurrence restrictions, minimizing the number of syntactic source-to-output paths subject to those conditions. Count paths by slots, including all paths from constants. A finite minimum exists. Discard unreachable gates.

Here is a normalization of this minimum.

* Partition into trees of like operations by joining a gate to its parent whenever it feeds just that slot and both operations agree. Each tree can be reassociated without changing the path count. A designated literal at the boundary is in an operation of the required type. If a tree contains several designated literals, they have the same sign. Putting one corresponding bit at zero forces the whole tree constant and cuts the occurrence of another label there. Pairing disjoint boundary literals within each such tree therefore costs at most $`O(E)`$ pairs by the preceding test. The number of designated labels on all these boundaries is also $`O(E)`$ since a tree with $`k\ge2`$ of them supplies $`\lfloor k/2\rfloor`$ pairs.
* Reassociate every tree with one designated literal so it enters the root directly. Such a root with one outgoing slot cannot feed a gate of its own operation. A multi-consumer root stays multi-consumer, counting slots. By the sign tests and the preceding exceptions there are $`g'=g-O(E)`$ labels having both signs in such single-literal trees. Mark the $`2g'`$ distinct roots of those literals. Write $`P_i=x_i\land A`$ and $`N_i=\neg x_i\lor B`$ for the two signs. Neither body is a raw designated literal.
* No marked gate feeds the opposite gate of its own label. Otherwise bypass the inner gate at that use by its body, by absorption. This respects all the initial occurrence bounds and allowed operations, even on the exceptional labels. It strictly reduces the path count, since the direct path through the inner literal disappears and the body paths only shorten.

Call the $c$ other gates the core. Count the output delivery as a single extra slot. For a marked gate let $a$ be its number of uses at core slots, including this delivery if applicable. It may also have marked consumers. Select at most two of those, taking
```math
b=\min\{\max(2-a,0),\ \text{number of marked consumers}\}.
```
The resulting arrows have distinct targets since each marked gate has at most one marked input. For $`a=0`$ we have $`b=2`$ apart from $`O(E)`$ exceptions. With only one consumer its label can be set to zero to cut this use, and no marked gate can be the sole consumer for two predecessors. No used gate has zero consumers counting the output.

Discard the following arrows $`R\to L`$ with labels $`r,i`$ respectively.

* If the signs coincide, putting $`x_r=0`$ cuts the sign at $L$.
* If they differ and $L$ has a marked consumer $J$, choose one such $J$. When it has the sign of $L$, put $`x_i=0`$. Otherwise put $`x_r=0,x_i=1`$, so $L$ copies $R$ and cuts the sign at $J$. In this latter case $J$ cannot have label $r$ since it has the sign of $R$ and cannot equal $R$.

Each position is used boundedly often. There are two possible signs, two selected targets per gate, one incoming marked wire and at most one further chosen consumer per target. Hence only $`O(E)`$ arrows were discarded. Each retained $L$ feeds only core slots. It can be forced to either value by $`x_i=0`$ or by $`x_i=1,x_r=0`$.

For each retained arrow give one unit to $L$ itself if it has at least two core uses. Otherwise send that unit to the **opposite slot** of its sole core use, dropping at most one unit for output delivery. The slots receiving units are distinct. Credit the occupying marked gate, if any, and let $h$ be the total received by a marked gate including its possible self unit. Let $U$ count core slots unoccupied by marks out of $`2c+1`$. Thus
```math
\sum b\le\sum h+U+O(E).
```

Two exceptions need care because the input opposite a private use of $L$ may have other consumers.

**One core use, no marked use.** Let $H$ be such a recipient with label $j$. It shares a gate with $L$, which has only this use. If $`j\notin\{r,i\}`$, force $L$ to the controlling value, cutting $H$. If $`j=i`$, the opposite signs cannot both feed that gate as sole uses by the normalization, since one has its operation. If $`j=r`$, then $`H\ne R`$ as $R$ has a marked use. Put $`x_i=1`$. The operands are now the two signs of $r$, with $L$ copying $R$. If $H$ has the operation of the consumer, $`x_i=0`$ instead forces $L$ to the controlling value since $L$ has the sign of $H$. Otherwise bypass $H$ by its body at this meeting by absorption, cutting its sole use.

**Two core uses and a self unit.** Let $H$ have label $j$ and selected predecessor of label $u$. At most one sender $L$ can have $`i=j`$, since only the other sign could send. For $`i\ne j`$ and $`i\ne u`$, force $H$ to cut the sole use of $L$. For $`i=u`$ the predecessor is the opposite gate to $L$, so $H$ and $L$ have the same sign. If that sign has the operation of the meeting set $`x_j=0`$. Otherwise put $`x_j=1`$ and bypass $L$ by its body against the copy of the opposite gate.

These tests use recipients with at most two core uses, senders with a single use and predecessors with at most two selections. Again the losses are $`O(E)`$. Thus, with errors summing to $`O(E)`$, each mark satisfies
```math
h+2\le 2a+b.
```
For $`a=0`$ use the two selections. For $`a=1`$ the only danger is a receipt with $`b=0`$, treated first. For $`a=2`$ the second test bounds the total by two. For $`a\ge3`$ use $`h\le a+1`$, so the slack is at least $`a-3`$. Adding and using $`\sum a=2c+1-U`$ gives
```math
4g'+U\le 4c+2+O(E).\qquad (2)
```
In particular the cost is at least $`2g'+c\ge3g-O(E)`$. If $`c=g'+o(n)`$, then $`U=o(n)`$, the sum of all positive slacks is $`o(n)`$, and the sum of $a$ over $`a\ge4`$ is $`o(n)`$.

## The test-only bound

To prove (1), set a free bit to one whenever this removes at least three gates by constant propagation and deleting unused gates. Tidy away trivial gates with constant inputs or repeated or opposite literals. Stop if at most $`O(E)`$ data bits remain. Otherwise all remaining bits have positive occurrences and all but $`O(E)`$ have negative occurrences. An output that is a source is impossible with two or more free bits because each has to be pivotal. Thus each bit having both signs feeds two distinct gates once each.

If one of these occurrences forces its gate constant on setting the bit to one, any consumer outside the two gates gives a third deletion. A forced output would make the remaining test constant. Hence such a gate feeds only the opposite sign gate, if present at all. With the same operation this gives a constant. With opposite operations bypass the inner gate by absorption, eliminating its sign. This costs at most $`O(E)`$ exceptional labels, by the sign tests with disjoint occurrences. Every remaining regular bit now has a positive AND and negative OR as required above. Charging them by (2), and each deleted bit by three, proves (1). All other gates, including gates devoted entirely to the auxiliary inputs, were counted in the budgets.

## Two tests for a deep positive path

Return to an **exact** decision circuit for the freely chosen $m$ data labels with all other data bits fixed to one. An occurrence path is directed from a signed source to the output, before any semantic simplification. Positive paths may have arbitrary negative paths beside them. We can first fix any bounded number of additional data bits to one. All conclusions count gates in the original cone doing the work.

Choose distinct free positions $`i,j`$. In addition to any test on the remaining data away from the underlying variables in $`i,j`$, we can program
```math
(x_i\land F)\lor x_j,
```
where $F$ gives the answer to that test. We can also choose a third position $k$ on variables disjoint from $`i,j`$ and, excluding those variables too, program
```math
(x_i\land F)\lor (x_j\land x_k).\qquad (3)
```
This costs at most $`O(v^2)`$ data labels from the family of remaining tests. Set the excluded data outside the displays to one.

To see this use the last reserve variable as mode. In the first mode force the clause at $i$ false and the one at $j$ true, in the other mode the reverse. This is possible even for the same underlying triple since the two signed clauses differ. In (3) make the clause at $k$ true in the first mode and false in the second. All these pins are conditional, using one pad and the mode literal. For a single test switch, force its clause false in the first mode and true in the second, and satisfy the optional zero in both by keeping its distinguishing literal true. The switch still has a different variable for this change. For a graph test, reduce the clauses to the free literals as before. Add the second-mode literal to each vertex disjunction and use four private variables per vertex for its chain. In the second mode turn all colours off and satisfy every required switch, which is possible regardless of the graph. All compulsory clauses except the data positions actually being tested have a reserve variable.

**Both paths pass through one gate.** Suppose every positive path of either $i$ or $j$ visits $K$. Fix everything else. Whenever the output is zero at $`00`$ and one at $`11`$, $K$ agrees with the output on the entire square. In fact a true-to-false change on decreasing the two bits can be followed to one of their positive literals along a path that drops throughout. Compare any true point to $`00`$ and any false point to $`11`$. This proves the assertion by following the change **through** $K$. In the first program above, fix $`x_i=1,x_j=0`$. The cone of $K$ now meets the whole family of tests on the remaining positions. By (1) it has at least $`3m-O(E)`$ gates.

**Only one operand is private.** Suppose every positive path of $i$ goes through the gate $`K=A\lor H`$, with no positive path of $i$ into $H$ itself. Suppose every positive path of $j$ goes through $H$, whose fanout is unrestricted. If no positive path of the third bit $k$ enters $H$, the cone of $H$ has at least $`3m-O(E)`$ gates. Indeed at $`x_i=x_j=1`$, whenever the output is one and lowering $i$ would turn it off, $H$ is zero. Otherwise it would stay one on lowering $i$, preventing the required fall at $K$. If lowering $j$ would turn off a true output, $H$ is one. Apply this to (3). For $`F=1`$ put $`x_k=0`$, making $i$ necessary, then raise $k$. The value of $H$ cannot increase. For $`F=0`$ put $`x_k=1`$, making $j$ necessary. Thus at the all-one setting of these three bits $H$ computes $`\neg F`$. Its dual, using the opposite signs of the same inputs and the other operation at each gate, computes $F$ at exactly the same gate cost. Apply (1) to the dual.

The [Lean path proof](../lean/TwoPositivePathsThroughOneGate.lean) gives `through`, `between` and `distinguish` in `CompactFusion.DAG` and the Boolean implication `recoverComplement`. It proves the local inferences, allowing arbitrary bypasses and fanout. The construction of the tests, including which auxiliary assignment to use for each, is by hand.

## Checks and limits

The [replay](../experiments/charging_only_wires_below_the_first_unsupported_conjunction.py) asks Z3 for violations on the full 32-position catalogue at four variables for each of 28 pairs on one triple. The common gate agrees on each required square. On unrestricted inputs both directions of agreement can fail. The shared operand in the one-private-operand test has genuine extra fanout, and both forcing events occur. A separate 209-variable construction programs (3) with one extra zero per switch and either overlapping or disjoint first two triples. Each case checks all eight settings of the displayed permissions on the empty graph, the seven-clique and each of its 21 single-edge deletions, 368 checks altogether.

The prior graph restriction uses the approximation method in the [fixed seven-clique proof](two-unsatisfiable-inputs-supporting-every-gate-of-one-proof.md#the-fixed-seven-clique-estimate). For comparison, [Krajíček and Oliveira, version 3, Theorem 2(1)](https://arxiv.org/pdf/1704.06241v3#page=3) allow zero oracle locality but do not specify the needed exponent at seven. [Yianni and Allahyar, version 1, Theorem 1.1](https://arxiv.org/pdf/2611.30887v1#page=1) concerns a list of binary identifiers with repetitions over the full binary basis. Neither that size convention nor that encoding is used here. The earlier wire calculation and its [local arithmetic](../lean/TwoInputSlotsAtASharedGate.lean) remain applicable. The additional conclusions here concern cones on which only the programmed tests are guaranteed. They give no depth bound, answer-specific algorithm or superpolynomial lower bound.
