# From an unsupported proof to two outputs without copying a gate

The [weak accepting proof test](which-shared-gates-meet-every-accepting-proof.md#the-remaining-sat-test-and-a-clean-replay) has **exactly the same finite threshold as ordinary decision** in the binary basis with signed inputs. The old conversion cost $`2s+1`$ gates at size $s$. The new one preserves each of the AND count, OR count and depth bounds. It works with unrestricted reuse, signed cancellation and incorrect candidates.

There is more information when the candidate actually accepts some negatives. Fix its whole output table $J$ and let $f$ be the target. Assume $`f\le J`$ and $`J\ne f`$. Among implementations of $J$ with **no** supported accepting proof on any positive, the minimum number of gates is
```math
1+\mathrm{size}(f,\ J\land\neg f).
```
The right side counts one OR above a **shared two-output circuit**, including any reuse between the outputs. On proper SAT the minimum here exceeds ordinary decision size by at least two gates. If we can choose the wrong table, there is an implementation blocking all positives within eight gates of ordinary decision size.

This removes the need to find a supported proof gate by gate in arbitrary wrong candidates at the original budget. It suffices to rule out exact separators in the very same budget. That separator lower bound for [SIZE](../OBLIGATIONS.md) remains open. The conversion is nonuniform and can use the true traces of all gates on all negative inputs.

## The test and the pointwise claim

Use a nonempty positive set $X$ and negative set $Y$, disjoint. We can work on a promise. Tables, correctness and comparisons between outputs then refer to $`X\cup Y`$. Reduce the circuit to the cone of one output $o$. Input literals of either sign and the constants are free. A gate is a binary AND or OR in a directed acyclic graph. A true accepting proof visits the output, both inputs of every visited AND and one true input of every visited OR. Use one choice per visited name. A set $`H\subseteq Y`$ supports the proof if each visited name, including the output and the visited sources, is true on some member of $H$. This member may differ from name to name. We say supported without specifying $H$ when we allow all of $Y$.

Call a name live if it is true somewhere on $Y$, dead otherwise. These labels are computed **before** any modification. Recompute the circuit with all dead names fixed to zero. A name is true in this evaluation precisely when it has a supported proof. Induct over the names and fix one surviving choice for each true OR. The result agrees with the original evaluation on $Y$ since every true name there is live.

Suppose the original output $J$ is live. We construct two outputs $F$ and $Q$ on a single circuit with the following properties.

* $Q$ is the recomputed output at every input. For every subset $`H\subseteq Y`$, the original output has a proof supported by $H$ if and only if $Q$ does.
* $F$ vanishes on $Y$ and accepts **every** input where $J$ is true but $Q$ is false. It can also accept inputs with a supported proof. It need not imply $J$ outside a promise.
* If any such unsupported acceptance exists, the joint circuit uses at least one fewer OR, no additional AND and no more depth than the original.

For a cover $`f\le J`$, this gives $`F\lor Q=J`$ on the promise. In particular when no positive has a supported proof, $`F=f`$ and $`Q=J\land\neg f`$. A dead output of a cover already computes $f$.

## Cut uses of a signal, keeping its other uses

Start from $o$. At every reached live gate descend to all live children. At an AND both children are live. At an OR at least one is. Mark the other child if dead and stop the descent there. Write $P$ for the reached live names and $B$ for the marked names. Each marked use is at a distinct OR. With $k$ such ORs and $`p=\lvert B\rvert`$, we have $`p\le k`$.

At each of these $k$ ORs bypass the gate by its live child. This rewires **every** use of the OR. It does not kill the dead child elsewhere. Recompute all values $w$ in this single modified graph. Use the modified original output for $Q$ and set
```math
F=\bigvee_{i\in B} w_i.
```
An empty union is zero. Each $w$ is bounded above by the original value, since internal gates are monotone in their immediate inputs. Thus $F$ vanishes on $Y$. Here is the reason it is safe to reuse the modified gates even **below** another marked name.
```math
\bigvee_{i\in B} w_i=\bigvee_{i\in B} C_i,
```
where $C$ denotes the original values. If every marked recomputation is zero, all the omitted OR inputs are zero on this same vector of values. Every original gate equation therefore holds. Acyclicity gives equality of the two entire vectors on this input. Individual marked signals need not be preserved.

Within $P$ the modified equations are the live recomputation. These names agree with their original traces on $Y$. In a proof supported by $H$ the marked children cannot be chosen. Suppressing their parent ORs passes the proof to $Q$. In the reverse direction, reinsert each suppressed OR above the retained child. Every member of $H$ supporting that child supports the OR. This proves the stronger subset assertion, including preservation of the minimum size of a supporting list. When $`J=1`$ and $`Q=0`$, a marked name must consequently be true. Otherwise even the original output has the recomputed value.

For the depth and gate count, select one reached parent for every member of $`P\cup B`$ except the output. Following parents ends at the output by acyclicity. Retain the tree paths from the marked names, with distinct leaves $B$. For $`p\gt0`$, contract unary runs and put one fresh OR at each branch point. This costs $`p-1`$ ORs. The leaf heights do not exceed the original depths of the marked names. Each branch point has enough depth for its OR by induction along the original paths. The joint outputs therefore fit at the original depth and save at least $`k-p+1`$ ORs. If $`p=0`$ then $`Q=J`$ everywhere and no saving is asserted.

## Exact costs and a positive-only extraction

For any nonempty $`S\subseteq X`$, consider a fixed wrong cover $J$ with the requirement to block supported proofs only on $S$. The preceding construction and a converse give
```math
\min \mathrm{size}(J\text{ blocking } S)
=1+\min\{\mathrm{size}(F,Q): F|_Y=0,\ Q|_S=0,\ F\lor Q=J\}.
```
Indeed, attach one OR to such a pair. On $S$ only the dead output $F$ can witness this OR. This charges just one OR, including when the outputs share gates. Thus the identity also works as a comparison of feasible AND and OR budgets separately. The converse may add a level of depth. For $`S=X`$ the pair is fixed and gives the formula at the start.

In particular at any separate AND, OR and depth ceilings, the existence of **some** cover with no supported proof on any positive is equivalent to the existence of an exact circuit at those ceilings. The reverse implication uses the dead output itself. This holds on arbitrary binary promises, without a literal assumption. The earlier comparison for [exact literal witnesses](which-shared-gates-meet-every-accepting-proof.md#the-large-loss-with-exact-literals-is-attainable) uses a different rule.

For the proper SAT catalogue, a bit one permits omission of a clause and zero requires it. Every three-variable set has all eight signed clauses in the catalogue. Every true literal at a negative is true at some positive. Take all bits one or require just one clause. In the pair for $`S=X`$ the nonempty second output $Q$ has no true positive. Among its ancestors including itself take a first signal true somewhere on $Y$ but nowhere on $X$. It cannot be a source or OR. It is an AND. Substitute zero for this signal when computing $F$ alone. This keeps $F$ unchanged on $X$ and cannot introduce a true output on $Y$. Thus one AND in addition to the OR can be saved for decision. For the other bound add to an exact circuit the AND of the eight negative literals on one triple, then OR the results. The new output accepts a negative, and on every positive only the original dead output can witness the OR. This costs seven ANDs and one OR. These are bounds on the minimum over wrong tables, with no claim that either is sharp for SAT.

## Expose only first failed ANDs

A second construction buys a different resource. It gives a normal form for exact minimum circuits. Assume every source true on a positive is live. In the full proper catalogue with at least four variables one can require all eight clauses on a different triple and set any chosen input either way. This proves the assumption for both signs.

Select all live names and the output. Close the selection downward as follows.

1. Follow both inputs at each OR and each AND with two live inputs.
2. At each AND with a dead input follow **one** such input.

Use a fixed choice per gate. Expose every selected dead AND with two live children. Recompute all live gates with dead OR inputs bypassed. Form the OR of the exposed ANDs, each using its two **recomputed** children. Call this output $E$.

Every term vanishes on $Y$. If $`E(x)=0`$ at a positive then any true selected name has a supported proof. Induct in gate order. Follow a true OR input. At a true AND with two live children the inductive proofs make both recomputed children true. If that AND were dead its term would fire. At a true AND with a dead child the selected dead child would already have a supported proof, which is impossible. This proves the induction, hence $E$ covers every unsupported positive. It computes $f$ for an exact circuit or for any cover blocking all positives.

Write $p$ for the number of exposed ANDs in this construction, $u$ for the number of live ORs with a dead child, $t$ for the number of selected dead ORs, $a$ for the number of selected dead ANDs with a dead input and $d$ for the indicator of a dead output. Count selected wires from dead names into their parents with multiplicity, including both uses if a child repeats. There are $`u+2t+a`$ wires. Every selected dead internal name except the output has at least one such use. Write $e$ for their total excess uses and $c$ for the number of such wires from dead sources. Then
```math
u+2t+a=p+t+a-d+e+c,\qquad p+e+c=u+t+d.
```
If $`p\gt0`$, rebuilding the output uses $`p-1`$ ORs, paid for by the $u$ bypasses and the $t$ discarded ORs with a saving of at least $`1-d+e+c`$. The only ANDs needed are live ones and the $p$ exposed gates. This gives separate budgets, with depth at most the original depth plus $`\lceil\log_2 p\rceil`$. If $`p=0`$, $E$ is constant zero.

For comparison, following **both** inputs at all gates also works. For every dead AND with at least one dead child free its gate slot for the combined budget. Let $`z_1,z_2`$ count the dead ANDs with one and two dead inputs respectively. With the new counts of exposed names, dead ORs, excess uses and dead sources the relation is
```math
u+2t+z_1+2z_2=p+t+z_1+z_2-d+e+c.
```
Thus the combined saving for $`p\gt0`$ is at least $`1-d+e+c+z_1`$. This second count allows an AND slot to become an OR.

### Consequences at exact minimum

Take an exact minimum-size circuit under the source hypothesis. Here $`d=1`$ and there must be at least one exposed name. The one-child construction omits every dead AND with a dead input, without increasing the OR count. Hence there are no such ANDs. Every dead gate except the output has exactly one use, since otherwise the excess would save a gate. Indeed now the two descents coincide. Thus **no dead signal is shared**. Even if a pure term fed a live OR, it can be moved to the final union without enlarging either budget.

In the resulting minimum circuit all the gates below the exposed products are live. Each is also true somewhere on $X$. Otherwise setting it to zero saves a gate while preserving all positives and never introducing a false positive. Every exposed product is necessary on some positive where the others all fail, since removing a redundant term also saves a gate. In particular there exists a minimum circuit of the following form.

* Compute a shared collection of gates all of which take value one on both classes, possibly on different inputs.
* Test pairs of these signals or literal sources by AND, where the two traces on $Y$ are disjoint. Every term has a private positive.
* Take a single tree of ORs of these products.

Minimum circuits used here have no depth constraint. The mixed signals can depend on both signs and have arbitrary fan-out. To prove the lower bound it would now suffice to rule out, at the original polynomial budget, **this one shared collection with its disjoint pairs covering all positives**. The disjointness condition alone does not charge the computation of the two input signals.

## Checks on signed SAT and on actual shared elimination

[Executable test](../experiments/cutting_a_false_acceptance_without_copying_the_shared_circuit.py). Count binary gates by reachable names. Source depth is zero. The script works from the original topological DAG, without charging De Morgan duals that are never reached.

On all $`2^{32}`$ permission inputs for four variables, the independent Boolean specification is the OR of the sixteen assignments, each requiring the four permissions for its falsified corners. Z3 checks the trace labels and pointwise implications by unsatisfiability of their negations. A gate $`h=g\lor z`$ combines one whole assignment $g$ with one raw permission $z$. Another assignment uses $h$ in place of $z$, while $g$ is retained independently. A false-positive term uses $h$ and requires eight zero permissions on another triple. Both $g$ and the modified assignment are marked in the wrong cover. Bypassing $h$ changes the modified assignment on actual inputs, and the lost acceptances there are covered by $g$.

| Circuit | Original AND, OR, depth | Boundary terms, bypasses | Joint AND, OR, depth | Exposed union AND, OR, depth |
|---|---:|---:|---:|---:|
| Exact | 48, 16, 20 | Dead output | Original alone | 48, 15, 7 |
| Wrong, blocks every positive | 56, 17, 24 | 16, 17 | 56, 15, 18 | 48, 15, 7 |
| Wrong, admits some supported positives | 56, 18, 25 | 16, 17 | 56, 16, 18 | 48, 15, 7 |

Next use the [shared elimination control](which-shared-gates-meet-every-accepting-proof.md#actual-shared-elimination) on the same 362 positive and 662 negative permissions. The labels in this test refer to the promise only. For the original 99,669-gate answer, there are 186 first empty ANDs, six of which fire on a positive after recomputation. Exactly two subsets of five cover the positives, costing 18,509 and 18,510 gates at depth 191 after trimming. The earlier 19 active weak losses and 15 covering subsets of five used the **original** child values. That test also asked which subsets hit every proof. Here the five products need only accept all positives after recomputation. Using all 186 costs 25,716 at depth 224. Both layouts agree on these counts.

Put $`W=(C\lor b)\land(C\lor\neg b)`$ around the old answer $C$, where $b$ is an XOR of two actual tag permissions, and take $`W\lor\neg C`$. This wrong cover has 52,831 ANDs, 52,833 ORs and depth 1,945. Its 18,124 bypasses expose 12,572 distinct marked children. The two outputs together cost 52,831 ANDs and 47,280 ORs at depth 1,892, sharing **27,569** internal gates. They give the exact positive and negative parts on all 1,024 inputs.

Sixteen further edits are checked against the actual clauses independently. The true mask is `cccc`. In the first layout, the original answer gives `cccc` and the exposed union gives `fffe`. In the second layout both give `8000`. This is a deliberate check on scope. A trace computed only on the promise can justify an incorrect change outside it.

## Prior comparison and verification

[Oliveira, August 2018, page 12](https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/approximation-method-fusion-note.pdf#page=12) explicitly considers a distribution of semi-filters chosen after seeing all ANDs. [Pich, June 2024, section 4.1 and Theorem 6](https://users.ox.ac.uk/~coml0742/papers/approxj.pdf#page=23) gives the completeness comparison for fusion. Those results motivate choosing signals after seeing the circuit. Here the test uses only genuine nonempty negative traces and chooses one accepting proof. The comparison needed is an exact joint gate count with a prescribed false-positive table. I found no such statement under searches for fusion, circuit approximation, gate elimination and shared complementary outputs. Priority is open.

[Cutting the upper boundary](../lean/CuttingTheFirstEmptyChildOfALiveDisjunction.lean) checks preservation of the recomputed union, coverage and rejection. [The remaining output](../lean/TheSupportersOfTheRemainingOutput.lean) checks the subset recursion and the pointwise identity for the full negative set. [First empty conjunctions](../lean/ExtractingEveryUnsupportedInputAtAFirstEmptyConjunction.lean) checks soundness and coverage for the lower construction. [The wire count](../lean/PayingForTheDisjunctionThroughEmptyTraceWires.lean) proves the aggregate inequalities from the local slot and use counts. The tree construction, its depth, the interpretation of the slot counts, the minimum-size consequences and the examples are handwritten or computational.

A clean archive of `11a8a26fb` passed the executable test and Lean 4.19.0 with mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, `--trust=0 -DwarningAsError=true`. Compile `CompactFusionMasks`, `ActiveFusionProjection`, `ChoosingOneAcceptingCertificate` and `TwoTestsForSupportingACertificate` before the four modules linked above, putting the upper cut before the remaining output. Printed dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`. Run `python3 -B experiments/cutting_a_false_acceptance_without_copying_the_shared_circuit.py` with Z3. No assumption about complexity classes is used.
