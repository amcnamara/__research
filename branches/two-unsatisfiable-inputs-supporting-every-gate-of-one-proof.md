# Two unsatisfiable inputs supporting every gate of one proof

Consider the full proper SAT catalogue on $v$ variables and $`n=8\binom v3`$ permission bits. A zero requires its signed clause. A cover is a single-output circuit accepting every satisfiable input. A proof at a true output follows both children at an AND and one true child at an OR, with shared names allowed. A list of inputs supports the proof if every visited name, **including the output and the input literals**, is true at some member of the list.

**Linear budget.** For some absolute constant $B$ and all sufficiently large $v$, every cover with fewer than
```math
3n-B n^{26/27}
```
binary AND/OR gates has a proof on a satisfiable input $x$ supported by **two unsatisfiable inputs**. They are obtained separately from $x$ by switching from one to zero on disjoint sets of at most 21 positions and one position. Both input signs and constants are free. The circuit can be nonuniform, with arbitrary depth, fanout and cancellation. A different convention charging an internal complement once regardless of reuse needs the usual dual copy conversion before applying this coefficient.

With $`2n-B n^{26/27}`$ in place of the displayed threshold, **one** unsatisfiable input within 21 deletions suffices. The conjunction of all $`x_i\lor\neg x_i`$ costs $`2n-1`$, and every proof fixes the whole input. Thus the leading coefficient for a single common negative is sharp.

The [previous propagation and pruning argument](which-shared-gates-meet-every-accepting-proof.md) converted failure with unrestricted support to a decision circuit at a factor of two. Here the calculation works on the candidate itself, including incorrect answers on negatives. In particular a correct circuit in the stated basis needs $`3n-O(n^{26/27})`$ gates. **SIZE is open.** The goal allows a different negative per name and asks for survival at every polynomial size exponent, at arbitrarily large lengths.

## Two ways to get a proof

All inputs in the argument below are original SAT permissions. A subcube fixes some of them, with its top $x$ setting the remaining bits to one. The probes $y,z$ are negatives obtained by two disjoint deletions as above.

* If no signal true at $x$ can fall at **both** probes, every proof there works. In particular it is enough to give for each deletion a set of possible falling names, with disjoint sets for the two deletions.
* For fixed $y,z$, give each name $g$ the constant $`k_g=g(y)\lor g(z)`$. Recompute the DAG, intersecting the result at each name with $`k_g`$, including at sources. This pruned value is true precisely when the name has a supported proof, by induction on depth. At $y$ and $z$ pruning preserves every value. Thus if $C$ accepts $y$ and the pruned output is increasing on the subcube containing $y$ with top $x$, a supported proof exists at $x$. The second probe $z$ can be outside this subcube.

We use the second test when the original computation on the subcube reduces to a small monotone circuit. For the transfer it suffices to prove the pruned implication on the interval between the accepted negative and the top. The ordinary circuit need not be correct. We will force it to accept a negative on the subcube, then prove monotonicity separately for its pruned output. A semantic monotonicity assertion about the original output alone would leave this last step unsupported.

We may set data permissions to one, propagate constants and discard unused gates. A supported proof in the reduced circuit lifts under this restriction. Restore a bypassed gate on a retained wire by taking that wire and any required fixed true child. That child has a fixed proof on the whole restriction, including at both probes. A gate taking identical children may be contracted as well. When using **two** probes we may also reduce an immediate pair of opposite raw literals to a constant. A restored true tautology needs just the literal true at $x$, which agrees at one probe because the deletions are disjoint. We do not use this last simplification for one probe. In all these operations a deleted name that must be restored has support directly, without an assumption about the power of the smaller circuit. The probes for any later choice keep the earlier fixed permissions unchanged.

## How to program freely chosen input positions

Let $`t=\lfloor v^{4/9}\rfloor`$ and reserve $`9t+3`$ variable names. Call a permission **data** if its three names all lie outside the reserve. This loses $`O(v^2t)`$ bits. Other permissions remain programmable. Write $`M=\binom t2`$ and $`E=v^2M=O(n^{26/27})`$. All constants in $`O(E)`$ are independent of the circuit.

Take $M$ disjoint groups of variable names outside the reserve. Each supplies a different free switch, a single data permission. Within each group we may additionally fix **one other** data permission to zero and any further ones to one. All other data are set to one except these controls and the switches.

We can make a selected clause into a single literal while satisfying the extra zero. Indeed the compulsory clause has a literal absent as a signed literal from the selected clause. Force that literal true. If the name is shared, this makes a selected literal false. Leave a different selected name free and force the other selected literals false. Without an extra zero just choose any of the three free literals. Pins use two false pads in the reserve. Three pad variables are fixed to zero by requiring seven of the eight clauses on them. Requiring the eighth clause too always yields a one-bit negative. We can also force the whole selected clause false, leaving its permission individually necessary.

Use the $M$ switches for the pairs of $t$ vertices. On each vertex use six reserved colour bits with at least one true, encoded by four proper ternary clauses with three more private names. For bits $`c_1,\ldots,c_6`$ use
```math
(c_1\lor c_2\lor p),\quad
(\neg p\lor c_3\lor q),\quad
(\neg q\lor c_4\lor r),\quad
(\neg r\lor c_5\lor c_6).
```
For an edge $`ij`$ with switch literal $u$, require $`\neg u\lor\neg c_{i,a}\lor\neg c_{j,a}`$ for each colour $a$. These clauses each use two reserve names. The graph of zero switches is six-colourable precisely when the print is satisfiable. A colouring sets one bit at each vertex and sets $u$ to the presence indicator. In the reverse direction adjacent lists are disjoint so one may choose any true bit per vertex. At the top the graph is empty.

The ability to find disjoint groups costs the error $E$. Each local test below involves a bounded number of data positions, and within each list of tests each position appears a bounded number of times. One test then meets $`O(v^2)`$ others in a variable name, because a variable lies on $`8\binom{v-1}2`$ signed triples. Greedy deletion gives $M$ variable-disjoint tests if there are more than $`O(E)`$ tests. We use only constantly many types of tests and specify how many arrows are selected even at high fanout.

## The fixed seven-clique estimate

For all sufficiently large $v$, no monotone circuit of at most $`3n`$ gates on edge **presences** accepts every pure seven-clique and rejects every six-colourable graph on $t$ vertices. Here a pure clique has just the 21 edges on its seven vertices.

For the precise constant, use the classical Razborov approximation method. The comparison with [Krajíček and Oliveira, version 3, Theorem 2(1)](https://arxiv.org/pdf/1704.06241v3#page=3) takes no oracle gates, hence zero locality and their overlap condition with parameter one. Their $`t^{\Omega(\sqrt k)}`$ statement for $`k`$ versus $`k-1`$ colours suggests the restriction but does not specify the exponent used here at seven. The following elementary specialization supplies it.

Approximate a gate by a union of clique terms on at most six vertices. A term on zero or one vertex is the constant one, canonically represented by the empty set. Start with edge terms and the two constants. At OR take union. At AND combine pairs by taking the clique on their vertex union, dropping unions of more than six vertices. Take $`p=\lceil1000\ln t\rceil`$. After either operation replace $p$ distinct equal-size sets forming a sunflower by their common core, repeating until impossible. The family has at most
```math
L=1+\sum_{j=2}^6 j!(p-1)^j
```
terms. Indeed a maximal disjoint family of $j$-sets has fewer than $p$ members unless there is a sunflower. Its union meets every set, so above the indicated bound one point lies in more than $`(j-1)!(p-1)^{j-1}`$ members. Remove that point and induct, starting with singletons.

On a random pure seven-clique every nonempty satisfied term lies within it. The only local false negative can be dropping a union, with probability at most $`L^2/\binom t7`$ per gate. On the complete multipartite graph of a random independent uniform six-colouring the only local false positive comes from replacing a sunflower by its core. Conditional on a properly coloured core, each petal succeeds independently with probability at least $`6!/6^6\gt1/65`$. Thus the chance of any such error at one gate is at most $`(2L+L^2)\exp(-p/65)`$, by the number of replacements. The families are fixed before drawing the graphs.

Since $`3n=O(t^{27/4})`$, the sum over gates of either error bound tends to zero. Propagate the one-sided implications in topological order, counting each shared gate once. The final approximation must contain at least one term, yet reject the random multipartite graph with probability tending to one. Every term hits with probability at least $`1/65`$, a contradiction.

Consequently a small monotone **cover** on the switch absences accepts some 21-deletion negative $y$. Otherwise dualizing it gives the forbidden separator. For the second probe take $z$ equal to the top with just the eighth pad clause required. This makes every positive switch literal available even if $y$ disagrees. A negative literal absent from both probes can be pruned to zero.

## The one-probe bound

Set a data bit to one whenever this deletes at least two gates by constant propagation. Stop once no such deletion is possible. If a remaining bit has no positive occurrence, force its clause false using the reserve. At the positive top any proof avoids its negative literal, and the same proof works when that one permission is deleted. A bit occurring at two different gates would still permit a two-gate deletion. A gate taking both signs of one input also permits a two-gate deletion through its parent, unless it is the output. An output depending only on a single input cannot block a one-probe proof while two other data bits remain. Use a different pivotal permission and leave the read bit unchanged.

Thus, except when already down to $`O(E)`$ data bits, the remaining data are positive only. Choose $M$ disjoint switches. The cover is monotone on this restriction, and a proof at the accepted negative $y$ persists unchanged at the top. If no such proof exists, the number of remaining bits is within the stated error. Each removed bit paid at least two gates, proving the one-probe claim.

## Which local uses can recur?

For two probes assume there is no supported proof as claimed. From now on work after any of the allowed simplifications fixing data to one. Treat $`3n`$ as an upper bound on the original size. The following tests each leave at most $`O(E)`$ instances in a list with bounded participation.

**Loss of a positive occurrence.** Suppose setting at most one extra zero and a bounded number of ones per tested bit $i$ leaves the following situation. Switching $i$ from one to zero cannot lower any signal except in a bounded local set of names. When two such tests have disjoint variables and disjoint exceptional names, force both selected clauses false by the reserve. At the top both bits are one. Deleting either gives a negative, and the two sets of possible falls are disjoint. This includes the case of no positive occurrence. In the applications the exceptions are the positive source and at most its one direct gate. All external uses are cut off by a constant gate or are nonincreasing in that bit. Unrestricted downstream sharing preserves the latter property by induction.

**Loss of a negative occurrence.** Suppose the corresponding settings eliminate every negative occurrence of $i$ from the output computation, both ordinarily and with the keep constants of the two-probe test. In the ordinary computation we require a syntactically positive circuit of no larger size. Taking $M$ disjoint tests then gives the monotone restriction above. The false positive $y$ and the pad negative $z$ give the required proof at the top. This applies when there is no negative occurrence in the first place.

Here are the rules verifying the two tests. A forced zero remains zero in the pruned copy since pruning only decreases values. A forced one used below comes from a literal fixed true on the subcube, or a chain of such fixed choices. This proof survives since $y$ belongs to the subcube. To cut off a use it suffices to force its consumer to a constant this way.

When the two signs of $x_i$ meet, a negative gate $`Q=\neg x_i\lor A`$ used at an AND with an argument $P$ implying $`x_i`$ can be bypassed at this use. In the ordinary AND replace $Q$ by $A$. In the pruned computation keep the constant of $Q$ as well. The pruned $P$ still implies $`x_i`$, so the negative term cannot help. This includes $`P=x_i`$ at the consumer itself and can be applied at several uses of $Q$. The other negative absorption is
```math
x_i\lor(\neg x_i\land A)=x_i\lor A.
```
In the pruned copy, the positive literal survives by $z$. If the negative literal survives, keep the mask of the inner AND on the $A$ term. If the negative literal does not survive, the inner term is zero. These rewrites use no extra gates in the ordinary calculation.

In the other direction, a positive $`P=x_i\land A`$ whose only exits are ORs with an argument true whenever $`x_i=0`$ cannot transmit a fall outside $P$ when $i$ goes to zero. This includes an exit into $`\neg x_i\lor P`$ itself. The same holds if the positive first gate is $`x_i\lor A`$ and its only exit is into $`\neg x_i\land(x_i\lor A)`$, which equals $`\neg x_i\land A`$. In these cases the only positive occurrence is in the indicated first gate.

All settings below cut a direct edge, or apply one of these absorptions at an exit. In the negative tests the only signs removed are in the stated local gates. Once these are bypassed, constants and all other inputs may be arbitrary functions of other switches. The reductions can therefore be done simultaneously, keeping outputs of earlier reductions as inputs of later ones. In particular no independence of the **values** on shared wires is needed.

## Removing three gates and counting what is left

Set a data bit to one whenever this deletes at least three gates by constant propagation and removal of unused gates. Apply the two-probe simplifications above. At the stopping point every remaining bit with both signs feeds exactly two distinct gates, once each. A third gate would have been deleted too. Missing signs cost only $`O(E)`$ exceptional labels.

Say an occurrence controls its gate if setting the bit to one forces that gate constant. A controlling gate with a further consumer outside its two incident gates gives the three-gate deletion. If the controlling gate is the output, the deletion leaves just a constant, so at most two gates remain. That small case already has only a bounded number of remaining data bits, apart from missing signs. Otherwise its only consumer must be the other incident gate. The consumer's other input must be the opposite literal, leaving the following cases up to ordering.

* $`x_i\lor A`$ feeds $`\neg x_i\land(x_i\lor A)`$, or $`\neg x_i\land A`$ feeds $`x_i\lor(\neg x_i\land A)`$. These are the two absorptions above.
* The gates are both ORs or both ANDs. Their result is constant. In the OR case the positive literal always survives by $z$. When a negative literal is needed to make the value one at $`x_i=0`$, it is present at $y$ if $`y_i=0`$. If $`y_i=1`$, the transfer only needs the face with $`x_i=1`$ between $y$ and the top. Equivalently take the positive-loss test, since the positive occurrence cannot cause a fall past this constant.

Only $`O(E)`$ labels have such controlling uses. Each test here has just its own label. Among the other labels each positive use is a gate $`x_i\land A`$, and each negative use is a gate $`\neg x_i\lor A`$. If two such labels feed the same gate, setting one to zero forces the gate constant and cuts the other occurrence. This is a bounded-participation test since each label feeds only two gates. Set aside both labels of every such pair.

There remain $g$ regular data bits with exactly $`2g`$ **distinct** first gates, two per bit. Call these gates marked for the rest of the count. A marked gate has a sign $+$ for AND or $-$ for OR, and a label $i$ for its literal. At $`x_i=1`$ it copies the other input. At zero it produces its controlling value, zero for $+$ and one for $-$. An arrow points from a gate to a consumer. Each marked gate has at most one incoming arrow from a marked gate. Its outgoing arrows can be numerous. Call all other gates the core. If the output is marked, count its delivery to the output as one additional core slot.

### Selecting two different consumers

For a marked gate $A$, let $`a_A`$ count the uses at core slots. A use at the opposite marked gate of the same label is called an own-label use. There is at most one.

1. When $`a_A=0`$, select two marked consumers with labels different from that of $A$. If there are fewer, set the sole other label to zero when present. This cuts that use, leaving at most the own-label use. For a positive gate the only possible exit now is an OR with its negative literal. For a negative gate the only possible exit is an AND with its positive literal. Apply the corresponding test above. There are only $`O(E)`$ shortages, since any proposed other consumer has just one incoming marked arrow.
2. When $`a_A=1`$ and there is a marked consumer of a different label, select one such consumer.
3. Otherwise select none.

Selections are distinct because of the single incoming marked arrow. Write $`R\to L`$ for a selection, with labels $r,i$ respectively. Discard the following $`O(E)`$ selections, counted as dropped units.

* If signs coincide, set $`x_r=0`$. This forces $L$ to the same controlling value, cutting its sign.
* Suppose the signs differ and $L$ feeds a further marked gate $J$ of a different label. Choose just one such $J$. If its sign is the sign of $L$, set $`x_i=0`$. Otherwise set $`x_r=0,x_i=1`$. Now $L$ copies $R$, which controls $J$. In the latter case $J$ has the sign of $R$, so it cannot carry label $r$, by uniqueness and acyclicity. Both tests leave the label of $J$ free.
* If $L$ feeds the opposite gate of its own label, set $`x_r=0`$. Now $L$ reduces to its raw literal. For positive $L$ the opposite OR is a tautology, cutting the negative sign. For negative $L$ the opposite AND is false, cutting the positive sign. In the tautology case the pruned value at the OR stays one on the interval from $y$ to the top. When $`y_i=0`$ its negative literal is retained, the positive literal is available by $z$, and $L$ survives whenever $`x_i=1`$. To see this last point one must also justify the keep constant of $L$.

The last keep constant needs care. At $z$ the data remain at the top, in particular $`x_r=0`$ by the fixed control, and $`x_i=1`$. The negative first gate at $r$ is true by its negative literal, so $L$ is true at $z$. Thus its keep constant is one. The OR itself is true there too. If $`y_i=1`$, only $`x_i=1`$ is needed. This also explains why using just $y$ could fail after such a simplification.

Each selection uses at most one further arrow here, and the terminal marked gate of that arrow has a unique marked predecessor. Every label occurs a bounded number of times, including in the role of $R$ since there were at most two selections per gate. From now on, a retained selection is a marked gate with only core uses. It can be forced to **either** constant by choosing $`x_i=0`$ or $`x_i=1,x_r=0`$. A forced one by either choice has a proof consisting just of the fixed data literals and their direct gates. When the label $i$ itself is being tested, fixing $`x_r=0`$ alone makes $L$ the raw literal, including in the pruned calculation on the interval when that literal is needed.

### The other input of a core gate

A selected gate with two or more core uses takes one unit itself. A selected gate $L$ with only one such use sends one unit to the **other input slot** of its core gate. Drop at most one unit for the final output. These other slots are distinct. A slot occupied by a marked gate $H$ credits $H$. Any other slot uses one of the unoccupied slots in the count of marked uses.

Two local restrictions on this rule give the bound. We spell out both, since ignoring a shared use at the opposite sign would charge too much.

**A recipient with one core use and no different-label marked consumer gets only $`O(E)`$ such units in total across these recipients.** Take the sole core meeting of $`L,H`$, the label $j$ of $H$, and its gate operation.

* If $`j\notin\{i,r\}`$, force $L$ to the controlling value of that operation. This cuts the core use of $H$, leaving at most its own-label use. This is the same shortage test as in step 1.
* If $`j=i`$, the two gates are opposite, with no own-label use. Indeed $L$ has only core uses and already has predecessor $R$. At an AND the negative gate can be bypassed, since the positive gate implies $`x_i`$. At an OR the positive gate cannot transmit a fall since the negative gate is true at $`x_i=0`$.
* If $`j=r`$, $H$ cannot be $R$, since $R$ has a different-label marked consumer. Thus $H$ has the sign of $L$. When this sign agrees with the core operation, set $`x_i=0`$ and cut $H$ there. Otherwise set $`x_i=1`$ so $L$ copies $R$. At an AND the negative $H$ can be bypassed against the positive $R$. If $H$ also feeds $R$, bypass it at that AND as well. At an OR the positive $H$ has no possible fall past either the OR or its own-label use at the negative $R$.

When an AND uses a copy of a positive gate in this argument, even a pruned copy implies its positive literal. For the OR case the claim only involves the ordinary signals.

**A selected recipient with two core uses receives at most one other unit, up to $`O(E)`$ exceptions.** Let $H$ now be this recipient, with label $j$ and selected predecessor of label $u$, and $L$ the sole-use sender. We need only treat $`j\ne i`$, because there is at most one other marked gate of label $j$, and it can send only once.

* If $`u\ne i`$, force $H$ to the controlling value, cutting the sole use of $L$.
* If $`u=i`$, the predecessor is the opposite gate to $L$, so $H$ has the same sign as $L$. If that sign matches the operation set $`x_j=0`$. Otherwise set $`x_j=1`$ so that $H$ copies the opposite gate. At an AND bypass negative $L$ against this copy. At an OR positive $L$ cannot transmit a fall.

In these two restrictions, each tested recipient has at most two core uses and each sender only one. The associated predecessors have at most two selected consumers. Thus all these failures jointly cost $`O(E)`$ by the disjoint-group test. We never ask for disjoint groups among all uses of a high-fanout name.

### Adding the charges

For a marked gate write $a$ for its core uses, $b$ for the number of selections made from it before discarding, and $h$ for units received including its own. The rules give, up to errors summing to $`O(E)`$,
```math
h+2\le 2a+b.
```
At $`a=0`$ this uses two selections. At $`a=1`$ there is no self charge, and any other charge requires one selection apart from the first restriction's exceptions. At $`a=2`$ a self charge leaves room for one other unit by the second restriction. Without a self charge there are at most two. At $`a\ge3`$ the bound $`h\le a+1`$ suffices.

For $c$ core gates, let $U$ be the number of slots unoccupied by marked gates out of $`2c+1`$, including the final delivery slot. The sum of $b$ is at most the sum of $h$ plus $U$ and $`O(E)`$ discarded units. Summing over the $`2g`$ marked gates gives
```math
4g+U\le4c+2+O(E).
```
If $d$ bits were fixed in the three-gate elimination, $`n\le d+g+O(E)`$. The original cost is at least $`3d+2g+c\ge3n-O(E)`$, as claimed.

## Shared gates on the full permission input

The [replay](../experiments/two_genuine_negative_rows_for_a_whole_sat_proof.py) tests 1,272 signed pairs up to relabelling. On the seven-clique construction it decodes the actual 232 compulsory clauses among 9,290,240 permissions. Z3 4.15.4 finds a model at the top and after every single edge is removed from the full clique. The program checks the words clause by clause. By inclusion this covers all proper subsets of the 21 edges. Requiring the whole clique gives an unsatisfiable instance. So does just the separate pad deletion from the top.

The other test takes the [shared elimination circuit](../experiments/sharing_boolean_elimination_under_the_affine_permission_guard.py) on 1,496 permissions among 211,119,840, on 542 variable names. In the earlier restricted test the 19 weak loss sites give 15 minimum five-site covers of the positives, but only one such set hits every proof. Here we allow all off-layout permissions to vary. Let $H$ denote the elimination output with its actual word checks, $P$ the conjunction of all off-layout permissions and $I$ the conjunction of $P$ with the requirement that each four-bit parity packet is constant. Use the full-input cover
```math
C=\bigl(H\land(P\lor\neg P)\bigr)\lor\neg I.
```
On $I$ the word solver is complete by binary elimination. On any input, $H$ verifies every compulsory clause in the layout. Outside $I$ the final OR always accepts.

Count the two rails of $P$ separately, each with 211,118,343 binary gates. Test each packet by comparing three entries to the first. Each disagreement takes three gates. OR the 1,122 disagreements together with $`\neg P`$, at a total of 4,488 gates including the comparisons. Three more gates and the 99,669 reachable gates of $H$ give 422,340,846 gates without charging a fused XOR or a free internal negation. Of the $H$ gates, 44,284 are shared. The replay checks the prior cancellation diagnostic including 312 XORs with overlapping operands. It represents the off-layout chains by their full lengths and their values on the test columns, without allocating a table with hundreds of millions of gate rows.

At edit 15 the top has $I$ true. Every proof of this cover there must visit $H$ and $P$. A common negative would satisfy both and thus have a checked word for every compulsory clause, which is impossible. But requiring all eight clauses on an untouched triple preserves the entire $H$ proof. It also preserves the inner tautology, its conjunction with $H$ and the output. The other negative, edit 13, drops just one layout permission. It preserves all of $P$. The two proofs read directly from $H$ in the two packet implementations have 46,801 and 48,624 visited names. All are checked, and the three SAT verdicts are verified on their decoded clauses. Disjoint deletions suffice even though they need to support different parts of the same proof.

Replacing the first disjunct by $`H\land I`$ preserves the Boolean function. Now that branch is false at **every** negative. At this particular positive the changed syntax prevents any supported proof. The theorem chooses its own positive, and simplifying the candidate before asking about its original names could change the answer.

## Scope, comparisons and checks

The initial comparisons were gate elimination, monotone approximation with oracles, affine dispersers, shared proof traces and circuit lower bounds for binary SAT. [Carmosino, Dang and Jackman, preprint version 1, Theorems 18 and 19](https://arxiv.org/pdf/2602.17942v1#page=14) treat the classical $`3(n-1)`$ gate bound and constructive error finding for parity. In our pruning problem the assignment used to remove a gate has to allow the later SAT restriction and recovery of the original proof. [Yianni and Allahyar, preprint version 1, Theorem 1.1](https://arxiv.org/pdf/2611.30887v1#page=1) obtain leading coefficient $`17/7`$ for decision with a binary list of variable identifiers and the full binary basis. [Mishra and Santhanam, ECCC report 260, revision 1, Theorems 1.1 and 4.1](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/#page=2) use affine dispersers for an explicit function in P with coefficient four in that basis. Fixing the eight clauses on one triple already leaves an enormous all-negative subcube here. The affine disperser hypothesis fails. Neither comparison gives the claimed conclusion for incorrect covers of the full permission input. [Göös, Kamath, Robere and Sokolov, ITCS 2019, Theorem 1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol124-itcs2019/LIPIcs.ITCS.2019.38/LIPIcs.ITCS.2019.38.pdf#page=2) give an exponential monotone bound for the three-variable XOR problem. The elementary clique test instead specifies the 21 deletions. Priority on these specializations remains unassessed.

[TwoTestsForSupportingACertificate](../lean/TwoTestsForSupportingACertificate.lean) checks the disjoint-loss implication, transfer from a leak under the stated preservation premise, and the two local negative bypasses. [TwoInputSlotsAtASharedGate](../lean/TwoInputSlotsAtASharedGate.lean) checks the local inequality and the summed budget with explicit error and supply hypotheses, including the final slot. Construction of the accounts from a circuit, the simultaneous restrictions, the catalogue embedding and the clique estimate remain handwritten. The clean Lean 4.19.0 run used trust zero and warnings as errors. The reported axioms are contained in `propext`, `Classical.choice` and `Quot.sound`.

Replay from this repository with the sibling math workspace and the installed Python with Z3. The commit fixes the sources of both the new checks and the older comparison.

```sh
set -eu -o pipefail
export PATH=$HOME/.elan/bin:$PATH ELAN_TOOLCHAIN=leanprover/lean4:v4.19.0
export LEAN_PATH=$(python3 - <<'PY'
from pathlib import Path
import subprocess
base=Path("../math").resolve()
deps=subprocess.check_output(["lake","env","printenv","LEAN_PATH"], cwd=base,text=True).strip().split(":")
print(":".join([str(base/p) for p in deps]))
PY
)
test "$(git -C ../math/.lake/packages/mathlib rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
lean --version
here=$(mktemp -d)
git archive c597170a235fc19c18ade0b990e448e3860f6a30 lean experiments | tar xf - -C "$here"
cd "$here/lean"
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in CompactFusionMasks ActiveFusionProjection ChoosingOneAcceptingCertificate TwoTestsForSupportingACertificate TwoInputSlotsAtASharedGate
do
  lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
cd ../experiments
for program in two_genuine_negative_rows_for_a_whole_sat_proof cutting_every_accepting_certificate_in_shared_elimination
do
  /opt/homebrew/bin/python3 -B "$program.py"
done
```
