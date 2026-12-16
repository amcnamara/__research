# More than three binary gates per SAT permission

There is an absolute $`\epsilon\gt0`$ such that for all sufficiently large $v$, the full proper signed three-literal SAT catalogue on $`n=8\binom v3`$ permissions needs at least
```math
(3+\epsilon)n
```
binary AND and OR gates. Constants and both signs of input literals are free. Reuse and depth are unrestricted. A zero requires its clause. A complement of an internal gate must be implemented like any other value.

Here is the support version. Let a cover accept every satisfiable input and allow arbitrary answers on the unsatisfiable ones. A name has support if true somewhere on an unsatisfiable input. Use both inputs of an AND and one true input of an OR in each accepting proof, choosing once at a shared name. Suppose **each** satisfiable input has **some** proof visiting a name without support. Select one such proof per input and take only the fragments below a first failure, including that failure. For $p$ distinct failures and $B$ gates with both input slots taken somewhere in those fragments,
```math
B+p-1\ \ge\ (3+\epsilon)n.
```
In particular a cover below the displayed size has a satisfiable input on which **every** proof has support. This follows from the [used slot comparison](charging-only-the-inputs-used-at-a-first-unsupported-conjunction.md), which pays the joining cost even when the fragments are shared.

The [earlier lower bound](two-unsatisfiable-inputs-supporting-every-gate-of-one-proof.md) gives $`3n-O(n^{26/27})`$ for decision and supplies two specific negative supporters for one proof below its threshold. Here the different names may use different unsatisfiable inputs without a bound of two. The result is linear. [SIZE](../OBLIGATIONS.md) asks for a superpolynomial conclusion. Neither a class separation nor a conclusion from $`P=BQP`$ follows.

## The tests we keep

Use the [programmed tests and wire count](what-two-positive-paths-through-one-gate-must-decide.md). We recall exactly what will be used. Reserve $`10\lfloor v^{4/9}\rfloor+4`$ underlying variables and call all signed triples outside this reserve data. A label is a data position. Take an arbitrary subset of $m$ free labels and fix all other data to one. Keep **every** input touching the reserve available. Write $`E=O(n^{26/27})`$ for the error scale of the tests. In this note the function on this domain is always exact SAT unless a test-only subcircuit is specified.

* Exact size is at least $`3m-O(E)`$. This remains true after more labels are fixed to one, with $m$ decreased accordingly.
* We can make any one free label necessary at the all-one data setting by programming the reserve. We can do so with one other arbitrary label fixed at zero. A local change at one label using at most one extra zero and boundedly many ones cannot remove all positive occurrences. Among a list of local changes with bounded participation of every label, at most $`O(E)`$ can remove all negative occurrences, provided the changes apply simultaneously on variable-disjoint groups. This uses the six-colourability restriction on disjoint switches. In particular missing signs cost $`O(E)`$ labels.
* If some gate meets all paths to the output from the **positive** literals of two different free labels, its cone including the gate has at least $`3m-O(E)`$ gates. Negative bypasses are allowed. One can first put a bounded number of other labels at one.
* Suppose all positive paths from $i$ go through $`A\lor H`$, none enter $H$, and all positive paths from $j$ go through $H$. If $H$ also has no positive path into it from a third label $k$ on variables disjoint from both, the cone of $H$ has at least $`3m-O(E)`$ gates. This is the one-private-operand test.

All of this counts gates, never copies of a gate in an unfolding.

## What a sequence of cost three would have to contain

Suppose the asserted strict improvement fails. Take a sequence with $v$ tending to infinity and $`s\le3n+o(n)`$ gates. The reserve touches only $`o(n)`$ positions. We will consider sequences of residual problems of the same kind with
```math
m=\Omega(n),\qquad s=3m+o(n).
```
The full sequence satisfies these conditions by the lower bound just recalled. Tidy away unused gates and gates with a constant input, with repeated inputs or with two opposite raw literals. Such simplification preserves the conditions. Count a use of a data literal by the slot it feeds. Output by a literal is impossible.

First, fixing any subset of the free data to one deletes at least as many gates as there are slots supplied by these literals of either sign. To see this mark those sources, and mark every gate with both operands marked. Call these names pure. Let $a$ count pure gates, $b$ those with one pure operand and $c$ those with none. If $p$ raw slots were supplied by the designated sources, then
```math
p+a\le 2a+b,\qquad c\le s-p.
```
Indeed each pure gate has an outgoing slot. The output is not pure, since the reserve can change the SAT answer even with all data set to one. The pure gates become constants and each gate with one pure operand can be bypassed or fixed.

Consequently the labels with four or more uses supply a total of $`o(n)`$ slots. Set the entire set of these labels to one. For $d$ of them with $p$ uses the residual bound gives $`p-3d\le s-3m+O(E)=o(n)`$, and $`p\ge4d`$. This also covers the case when very few labels remain.

Second, take all free data as the designated sources. Count distinct functions of the reserve obtainable by fixing the data arbitrarily. The number is at most
```math
3^{2c+1}\le 3^{2(s-p)+1}.
```
Indeed each input of each of the $c$ gates and the final output have three possibilities. Follow the fixed wiring backwards through the gates with a single pure input. Either it supplies a constant, or the value of a single predetermined preceding gate or reserve source passes through unchanged. This also holds with arbitrary sharing. The [formal bound](../lean/CountingTablesAfterFixingEveryDataWire.lean) is `CompactFusion.DataWires.count`.

SAT supplies at least $`2^{m/8}`$ such functions. Some Boolean assignment falsifies at least $`m/8`$ free clauses. They are on different underlying triples. Vary those bits, leaving all other data one. To read any one bit, fix the assignment to the complement of the chosen assignment **except** on that bit's three variables. Among the selected clauses this falsifies exactly that one. The reserve can force the assignment. Thus
```math
s-p\ \ge\ \frac{m}{16\log_2 3}-\frac12.
```
Since missing signs cost $`o(n)`$ labels, a positive fraction of the labels have exactly two uses, one of each sign.

Ignore $`o(n)`$ labels from now on when specifying the regular two-use labels. Each has two different first gates, and neither gate has another raw data operand. Indeed fixing that other literal to the controlling value would cut the sign in question. The other label has bounded participation if it has at most three uses, and the high-use labels supply only $`o(n)`$ slots.

We use the following packing observation repeatedly. With one demonstration per label, a linear number of demonstrations that setting a label to one deletes four gates within three steps by constant propagation is impossible. Choose four such gates for each, following the assigned literals, including both raw gates when appropriate. A gate is within three forward steps of at most fourteen data labels by binary fan-in. A greedy packing therefore gives a linear number of disjoint quartets. These propagations work simultaneously since each claimed constant is forced by its own assignment. A copy gate receiving a known constant can always be deleted too. For $d$ chosen labels this gives $`4d\le s-3(m-d)+O(E)`$, a contradiction.

Say a raw occurrence **controls** when it forces a constant at its gate on putting its label at one. Up to $`o(n)`$ exceptions, the two-use labels therefore have one of the following three forms. The bodies may all be shared.

| Type | Positive first gate | Negative first gate | Controlling occurrence |
| --- | --- | --- | --- |
| Mixed | $`x_i\land A_i`$ | $`\neg x_i\lor B_i`$ | None |
| Or | $`x_i\lor A_i`$ | $`\neg x_i\lor B_i`$ | Positive |
| And | $`x_i\land A_i`$ | $`\neg x_i\land B_i`$ | Negative |

Here and below an outgoing use at a consumer counts slots, so there cannot be two uses of one gate at the same consumer in a tidy circuit. For the last two types the controlling gate feeds just one consumer. That consumer is outside the two raw gates, has the opposite operation and has no raw data operand. To verify all these claims, consider a label with at least one controlling occurrence.

1. A connection from one raw gate into the other with the same operation gives a constant at the latter, saving a gate even without fixing the label. A linear number of these constants is impossible by the residual bound. With opposite operations, if the inner gate has no other use, bypass it by its body there by absorption. This cuts a sign and gives only $`O(E)`$ such labels. Thus every controlling gate has an external consumer, except on the stated exceptional set. It cannot itself be the output because the reserve can still vary the answer.
2. Two distinct external consumers of controlling gates give four deletions. If both occurrences control and there is just one common external consumer, it receives two constants. It is not the output and it forces a fourth deletion. This excludes double control up to $`o(n)`$ exceptions.
3. With one controlling gate and just one external consumer, a consumer of the same operation also becomes constant. If it feeds only the other raw gate, that gate too becomes constant at this setting and has a further consumer outside the three gates. This still gives a fourth deletion within three steps, using the direct literal at the other raw gate to count distance. A consumer with any other outgoing slot already gives four. Finally, a raw operand at the external consumer must be of another label. Fixing it to a controlling value cuts the sole exit of the controlling sign. Apply the bounded participation test or count the high-use slots as before.

## Reducing to a single type

One type has positive limiting density on a subsequence. We can assume **all but** $`o(n)`$ labels have that type. Here are details to keep the error terms under control and to avoid assuming the circuit has small fanout.

Fix the type and a number $`\delta\gt0`$ such that a sequence as above has at least $`(\delta-o(1))n`$ labels of that type. Count by raw operations and two uses only, allowing the exceptional labels. Consider all sequences of tidy exact circuits with this many such labels, with $`s=3m+o(n)`$ and $`m/n`$ converging. Minimize the limit of $`m/n`$. The infimum is attained as a limit by diagonal choice. For accuracy $`1/j`$, choose a sequence within $`1/j`$ of the infimum and take one instance at increasing $v$ with the two normalized errors and density shortfall at most $`1/j`$. The resulting limit is at least $`\delta`$.

If a positive fraction of labels outside the chosen type remain, pass to a subsequence where this persists. A linear number of them have either three uses or two uses with one controlling occurrence. In making this assertion handle the mixed type **first**. If mixed has positive density, take it as the chosen type. Once this possibility is excluded, mixed has density zero on every such sequence and either other type can be chosen.

For each of these outsiders mark three gates to delete at its setting one. For three uses take its three raw gates. For two uses take both raw gates and the sole consumer of the controlling gate. They are distinct and, with $`o(n)`$ exceptions, none is a raw gate of any label of the chosen type. For a consumer this follows from the preceding exclusion of a raw operand. For a raw gate shared with another label it follows from the same sign test on the two-use label. Pack a linear number of disjoint triples by the bounded fan-in argument. Set their $d$ labels to one, deleting the triples. We have spent at most $`s-3d`$ gates on a circuit for $`m-d`$ remaining labels. Further tidying removes only $`o(n)`$ gates by the residual bound. Each original literal slot of an untouched label stays at its gate until that gate is removed. Thus no more than $`o(n)`$ labels of the chosen type are lost. In particular, bypassing a gate with many consumers can create many uses of a literal, but changing its original count this way requires removing one of its original incident gates. The new sequence, passing to a convergent subsequence, contradicts minimality.

We now exclude each single type. In every case write $`g=m-o(n)`$ for the number of regular labels kept.

## Mixed gates

Use the [normalized accounting lemma](what-two-positive-paths-through-one-gate-must-decide.md#an-accounting-lemma-with-slack) on these labels. Its replacements preserve exact SAT and may drop $`o(n)`$ more labels from the marked list. Use $g$ for the final count, so there are $`2g`$ marked gates and $`c=g+o(n)`$ core gates. We retain the notation $`a,b,h,U`$ of that lemma. In particular $`U=o(n)`$, the total positive slack in $`h+2\le 2a+b`$ is $`o(n)`$, and marks with $`a\ge4`$ supply $`o(n)`$ core slots.

A mark with exactly one outgoing use, at a core gate, feeds the opposite operation by normalization. The output delivery costs at most one exception.

**Few positive marks are private to one core gate.** For such a $`P_i=x_i\land A_i`$ the sole consumer is an OR. If the other slot is unmarked charge it to $U$. If it is a negative $`N_j`$ with $`j\ne i`$, set $`x_j=0`$ to cut $`P_i`$, impossible. With $`j=i`$ bypass $`P_i`$ at this use by its body by absorption. Thus only a positive $`P_j`$ remains.

Suppose a linear number of such private positive marks meet positive siblings. Take the earliest such sibling $H$ in topological order. **None** of the private positives in that list can be in its cone. Their only exits go to ORs strictly after their siblings, hence strictly after $H$. In particular the cone lacks the positive path of some third label $k$ disjoint in variables from $i$ and $j$, since only $`O(v^2)`$ positions touch those variables. The one-private-operand test forces at least $`3m-O(E)`$ gates in that cone. It omits a linear number, contradicting $`s=3m+o(n)`$. This argument also handles repeated use of the same sibling.

**Few units from other gates reach positive marks.** A positive sender with only one core use and no marked use is exceptional by the preceding paragraph. A negative sender $`N_i`$ of this kind feeds an AND. If the other slot is $`P_j`$ with $`j\ne i`$, then $`x_j=0`$ cuts $`N_i`$. For $`j=i`$ bypass $`N_i`$ there. Apply the bounded participation sign test to recipients with $`a\le3`$. Those with $`a\ge4`$ have $`o(n)`$ slots altogether.

Now a positive with $`a\ge2`$ normally has $`h\le1`$, so it incurs positive slack. One with $`a=1`$ and some marked use normally has $`h=0,b=1`$, also incurring slack. Those with $`a=1`$ and no marked use are the private ones just excluded in bulk. Thus $`g-o(n)`$ positive marks have $`a=0`$. They must select two marked consumers each, up to $`o(n)`$ discards. Surviving selections go to the opposite sign and have distinct targets. There are only $g$ negative marks. This contradiction excludes the mixed type.

## A count on paths with one predecessor

The other two cases will use the following elementary observation. In a directed acyclic graph take some vertices with at most one incoming edge each, and add specified exit slots, one new sink per slot. Retain just vertices and edges on paths to those slots. With $q$ slots this forest has at most $q$ vertices with multiple outgoing edges. In fact the sum of the outdegrees minus one over internal vertices is at most $q$, by the bound on indegrees.

Distinguish $g$ retained vertices as starts. From a start follow the unique forward edge up to the next start, stopping unsuccessfully at a fork or exit if encountered first. This gives at least $`g-2q`$ successful intervals. Failed starts have distinct first obstructions by the indegree bound. Successful intervals, including their first vertex but excluding the next start, are disjoint and have distinct next starts. Edges directed into a start count in this argument, even if its other input will be the cause of a change. No estimate limits the lengths of the intervals.

## Two OR gates

Write $`P_i=x_i\lor A_i`$ and $`N_i=\neg x_i\lor B_i`$. The former has a single consumer $`K_i`$, an AND gate outside the raw pairs. These consumers are distinct up to $`o(n)`$ exceptions. If a linear number of pairs shared one, choose the earliest shared consumer among them. It meets every positive path from the corresponding two labels. Its cone omits a linear number of later consumers because each has only two slots. This contradicts the two-positive-path test.

Discard all members of shared pairs from the counted labels. We now have $`3g`$ distinct gates of the forms $`P_i,N_i,K_i`$ and only $`o(n)`$ others. At the all-one setting of these $g$ labels, every $`P_i`$ is one. Each $`K_i`$ copies its other input and each $`N_i`$ its body. Use the preceding forest on these latter two kinds of gates. It includes edges to their copy slots and exit slots in other gates or at the output, **excluding** entry into any $`P_i`$. There are $`o(n)`$ such exits. Every $`K_i`$ is retained. Indeed on lowering just $i$ from the all-one data setting at an appropriate reserve assignment, some path from the positive literal through $`K_i`$ drops throughout. It cannot drop at another $`P_h`$ since $`x_h=1`$, or return to $`P_i`$ by acyclicity.

Take the successful intervals between starts $`K_i`$ and $`K_j`$. Other directed paths from $`K_i`$ avoiding $`K_j`$ can only reach the output by entering some $`P_h`$. More precisely, before that first entry they must leave the interval along an edge to a discarded copy vertex, or enter a $`P_h`$ directly. An earlier exit or a second retained direction would have stopped the interval. Such a first entry can belong to at most one interval. Its body slot is unique, and the preceding copy vertices have at most one predecessor in the graph. Tracing back reaches at most one of the disjoint intervals before leaving the discarded part. Thus all intervals together have at most $g$ such first entries.

For a linear number of intervals there are at most four first entries each. Set those labels $h$ to one, except for $i$ and $j$. Entry into $`P_i`$ from $`K_i`$ is impossible and $`P_j`$ can only feed $`K_j`$. The other $`P_h`$ can be replaced by constant one, so all remaining positive paths of $i$ and $j$ meet $`K_j`$. Choose the interval with earliest next start among these intervals. Its next start must have a cone of size at least $`3m-O(E)`$, but a linear number of other next starts lie strictly later. Replacing a forced value by a constant cannot add an ancestor. This excludes the OR type.

## Two AND gates

This time $`P_i=x_i\land A_i`$ and $`N_i=\neg x_i\land B_i`$. There are $`g+o(n)`$ other gates. Set the $g$ labels to one and track forced **zeros** from the $`N_i`$. Propagate a zero at either input of an AND, or from both inputs of an OR. No $`P_i`$ is forced zero. On its own pivotal test the true output must drop along a path through $`P_i`$, so this gate is true at the top for some reserve assignment. The output is not forced zero either.

Partition the other gates into $r$ forced zeros, $t$ ORs with exactly one forced input, and $b$ gates with no forced input. Let $u$ count $`N_i`$ whose body is forced zero. Then $`u=o(n)`$. Indeed, keep just these labels free among the data. All forced zeros remain zero. This follows in topological order since the other negative gates have their raw zero, and these $u$ have a forced body. Replacing zeros by constants eliminates the negative occurrences of all $u$ labels. The sign test applies with all other data set to one.

There are $`g+r`$ forced gates, each with a consumer. They feed at most $`2r+t+u`$ slots. Hence
```math
g+r\le 2r+t+u,\qquad r+t+b=g+o(n).
```
It follows that $`b=o(n)`$ and the total excess of the outdegrees of the forced gates above one is $`o(n)`$.

Use the path count with vertices $`P_i`$ and the $t$ ORs. The incoming slot is the body at $`P_i`$ and the unforced slot at each OR. Take exits into the $b$ gates and the output. We ignore wires entering forced gates. All the $`P_i`$ are again retained, by the descending path at the pivotal test. This path cannot drop at an already forced zero. Thus we get $`g-o(n)`$ intervals from $`P_i`$ to the next $`P_j`$.

Each such interval must contain an OR. Otherwise $`P_i`$ is the body of $`P_j`$. At $`x_i=0`$ this would make $`P_j`$ zero regardless of $`x_j`$, eliminating its positive sign in the single test with that extra zero. Consequently $`t\ge g-o(n)`$ and $`r=o(n)`$. All but $`o(n)`$ intervals have exactly one OR. For all but $`o(n)`$ of these the forced arm is a direct $`N_h`$, since the $r$ forced core gates have only $`o(n)`$ outgoing wires in all. We have reached
```math
P_i\longrightarrow P_i\lor N_h\longrightarrow P_j.
```
We must have $`h=i`$. If $`h\ne i,j`$, set $`x_h=1`$ in the last test, again cutting the positive of $j$. If $`h=j`$, the input of $`P_j`$ becomes $`N_j`$ at $`x_i=0`$, so $`P_j`$ is identically zero there too.

Thus $`g-o(n)`$ labels have a selector $`P_i\lor N_i`$ on the path. We may demand that $`N_i`$ has no other use by the outdegree bound. For the positives, these intervals have already occupied all but $`o(n)`$ body slots of the $`P_j`$ and all but $`o(n)`$ unforced slots at the $t$ ORs. The $r$ and $b$ gates and delivery contribute only $`o(n)`$ slots. Discarding $`o(n)`$ more labels, every additional use of $`P_i`$ is as body of some $`N_h`$. It cannot be $`N_i`$ itself since that conjunction would be identically zero and its negative sign dispensable.

Join two surviving labels by an undirected edge whenever either positive feeds the other's negative body. There are at most $g$ edges on $`g-o(n)`$ vertices. In particular a linear number of vertices have degree at most four and a greedy independent set among them has linear size. Set all other data to one, leaving these independent labels free. Every extra positive use just described now enters a negative gate with raw input zero and can be cut. Thus each surviving variable enters the rest of the computation solely through its selector. Neither of its selector bodies can depend on it, by this wiring and acyclicity.

This last configuration uses exact monotonicity of the **output**. For one such label, freeze all other bits for the argument. Write $R$ for the whole context of its selector, monotone in the selector value regardless of the number of uses. Write $`A,B`$ for the bodies. We have $`R(B)\le R(A)`$ by monotonicity of SAT in $`x_i`$. Therefore
```math
R((x_i\land A)\lor(\neg x_i\land B))
=R(A\land(x_i\lor B)).
```
For $`x_i=1`$ both sides equal $`R(A)`$. For $`x_i=0`$ use the displayed inequality when $`A=0`$, and direct evaluation when $`A=1`$. This is [`removeNegativeSelector`](../lean/TwoPositivePathsThroughOneGate.lean). It saves one gate with all external uses preserved. Apply it successively. The remaining selectors still have their own private arms and shared outputs, and the exact answer is unchanged at every step. Hence a linear number of additional gates can be removed after retaining the independent labels.

For this last restriction we need only the sign test on the independent set of linear size. Once the rewrites are performed the circuit has at most the old linear size and **no negative occurrence** of any retained label. All test controls on the remaining labels and the reserve are still available. This contradicts the six-colourability test. This last argument avoids any assumption that savings on the selectors are additive with earlier eliminations.

All three possibilities contradict the proposed sequence, establishing the absolute positive gap.

## Coverage of the argument

The proof above is by hand. Lean checks the residual table estimate, the two Boolean path inferences, the selector identity and the [count on the visited slots](../lean/CountingOnlySlotsUsedInFailingProofs.lean). It does not yet prove the asymptotic reduction or the exhaustion of the three wiring types. The [small replay](../experiments/charging_only_wires_below_the_first_unsupported_conjunction.py) checks the path tests on full inputs and the support distinction on both positive and adverse controls. It does not measure the asymptotic coefficient.

Subfunction counting is classical. In the language of [Beame, Grosshans, McKenzie and Segoufin, version 1, section 2.1](https://arxiv.org/pdf/1608.01932v1#page=4) we count subfunctions on one reserve block. A general bound by the total number of assignments outside the block would give no saving here. We charge the three possible actions of each surviving slot, even with shared gates. A mixed-function hypothesis demanding distinct residual functions for every two settings on any large block is false on the catalogue. Fixing all eight bits of one triple to zero already makes every further setting give the same constantly rejecting restriction. The [test-only comparison](what-two-positive-paths-through-one-gate-must-decide.md#checks-and-limits) explains the different SAT encoding and the graph lower bound used here. Priority beyond these comparisons is open.

For the current size question the useful conclusion is a strictly larger **linear** obstruction tied to the visited proofs. The restriction and classification above rely on a vanishing fraction of surplus gates. They give no corresponding exclusion at arbitrary polynomial budgets.
